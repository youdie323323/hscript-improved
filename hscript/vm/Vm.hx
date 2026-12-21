package hscript.vm;

import haxe.Constraints.IMap;
import haxe.ds.Vector;
import hscript.cache.AccessBehaviourCache;
import hscript.cache.AccessBehaviourCache.BehaviourKind;
import hscript.cache.VariableLocation;
import hscript.Expr;
import hscript.HEnum.HEnumValue;
import hscript.utils.UnsafeReflect;
import hscript.vm.OpCode;
import hscript.vm.Proto;

/**
 * Extreme register-based bytecode VM for hscript-improved:
 * - Unboxed Int / Float / Dynamic triple-register frames (zero GC alloc for numeric math)
 * - Zero-try/catch hot dispatch loop (try/catch handled outside via zero-cost TryHandler table)
 * - Fused compare-and-jump instructions (OP_JMP_CMP)
 * - Per-(Interp, Proto) Global & Static-Method Inline Caches with O(1) version invalidation
 * - Pooled 1..4-arg native call buffers & zero-alloc unboxed VM-to-VM calls
 */
@:access(hscript.Interp)
@:access(hscript.CustomClass)
@:access(hscript.CustomClassHandler)
@:access(hscript.cache.VariableCache)
@:analyzer(optimize, local_dce, fusion, user_var_fusion)
class Vm {
	static final EMPTY_ARGS:Array<Dynamic> = [];

	/** Execute a top-level Proto with Interp error handling (mirrors Interp.exprReturn). */
	public static function executeTop(interp:Interp, proto:Proto):Dynamic {
		if (proto.fallbackExpr != null) {
			return interp.exprReturn(proto.fallbackExpr);
		}
		try {
			execFromHaxe(interp, proto, null, null, 0);
			return boxReturn(interp);
		} catch (e:Error) {
			interp._vmErrProto = null;
			if (interp.errorHandler != null) {
				interp.errorHandler(e);
			} else {
				#if hl
				hl.Api.rethrow(e);
				#elseif cpp
				cpp.Lib.rethrow(e);
				#else
				throw e;
				#end
			}
			return null;
		} catch (e:Dynamic) {
			if (interp.errorHandler != null) {
				reportBoundaryError(interp, proto, e);
			} else {
				interp._vmErrProto = null;
				#if hl
				hl.Api.rethrow(e);
				#elseif cpp
				cpp.Lib.rethrow(e);
				#else
				throw e;
				#end
			}
			return null;
		}
	}

	/** Returns true if interp is currently suspended inside an active user try/catch handler. */
	static function isInActiveTry(interp:Interp):Bool {
		var p = interp._vmProto;
		if (p == null) return false;
		var tt = p.tryTable;
		if (tt.length == 0) return false;
		var failPc = interp._vmPc;
		for (i in 0...tt.length) {
			var h = tt[i];
			if (!h.isBypassCleanup && failPc >= h.startPc && failPc < h.endPc) return true;
		}
		return false;
	}

	/** Call a VmClosure from Haxe with an Array<Dynamic> of arguments. */
	public static function callClosureFromHaxe(closure:VmClosure, args:Array<Dynamic>):Dynamic {
		var interp = closure.interp;
		if (interp.variables == null) return null;
		var proto = closure.proto;
		if (proto.fallbackExpr != null) {
			return interp.exprReturn(proto.fallbackExpr);
		}
		var argc = args == null ? 0 : args.length;
		try {
			if (argc < proto.minParams) {
				var str = "Invalid number of parameters. Got " + argc + ", required " + proto.minParams;
				if (proto.name != null)
					str += " for function '" + proto.name + "'";
				vmError(interp, proto, 0, ECustom(str));
			}
			execFromHaxe(interp, proto, closure.upvalues, args, argc);
		} catch (e:Error) {
			if (interp.errorHandler == null || isInActiveTry(interp)) {
				if (interp.errorHandler == null) interp._vmErrProto = null;
				#if hl
				hl.Api.rethrow(e);
				#elseif cpp
				cpp.Lib.rethrow(e);
				#else
				throw e;
				#end
			}
			interp._vmErrProto = null;
			interp.errorHandler(e);
			return null;
		} catch (e:Dynamic) {
			if (interp.errorHandler == null || isInActiveTry(interp)) {
				if (interp.errorHandler == null) interp._vmErrProto = null;
				#if hl
				hl.Api.rethrow(e);
				#elseif cpp
				cpp.Lib.rethrow(e);
				#else
				throw e;
				#end
			}
			reportBoundaryError(interp, proto, e);
			return null;
		}
		return boxReturn(interp);
	}

	/** Mirrors Interp.exprReturn: routes a non-hscript error escaping to Haxe into errorHandler with the failing script line. */
	static function reportBoundaryError(interp:Interp, proto:Proto, e:Dynamic):Void {
		var p = interp._vmErrProto != null ? interp._vmErrProto : proto;
		var pc = interp._vmErrProto != null ? interp._vmErrPc : 0;
		interp._vmErrProto = null;
		var errStr = interp.printCallStack ? Std.string(e) + "\n" + haxe.CallStack.toString(haxe.CallStack.exceptionStack(true)) : Std.string(e);
		#if hscriptPos
		interp.errorHandler(new Error(ECustom(errStr), 0, 0, p.origin, p.getLine(pc)));
		#else
		interp.errorHandler(Error.ECustom(errStr));
		#end
	}

	/** Create a Haxe-callable Function backed by a VmClosure, registered for zero-alloc VM-to-VM calls. */
	public static function wrapClosure(closure:VmClosure):Dynamic {
		var fn = Reflect.makeVarArgs(function(args:Array<Dynamic>):Dynamic {
			return callClosureFromHaxe(closure, args);
		});
		closure.haxeFn = fn;
		closure.interp._vmClosures.set(fn, closure);
		return fn;
	}

	static inline function boxReturn(interp:Interp):Dynamic {
		var t = interp._vmRetTag;
		if (t == 1) return (interp._vmRetInt : Dynamic);
		if (t == 2) return (interp._vmRetFloat : Dynamic);
		var d = interp._vmRetDyn;
		interp._vmRetDyn = null;
		return d;
	}

	static inline function allocFrame(interp:Interp, size:Int):VmFrame {
		var pool = interp._vmFramePool;
		if (pool.length > 0) {
			var f = pool.pop();
			f.ensureSize(size);
			return f;
		}
		return new VmFrame(size);
	}

	static inline function releaseFrame(interp:Interp, f:VmFrame, size:Int):Void {
		var regs = f.regs;
		var tags = f.tags;
		for (i in 0...size) {
			if (tget(tags, i) == 0) {
				dset(regs, i, null);
			}
		}
		var pool = interp._vmFramePool;
		if (pool.length < 32) {
			pool.push(f);
		}
	}

	// ---- Zero-bounds-check array accessors ----
	static inline function cget(code:Vector<Int>, idx:Int):Int {
		#if cpp
		return cpp.NativeArray.unsafeGet(code.toData(), idx);
		#else
		return code[idx];
		#end
	}

	static inline function kget(consts:Vector<Dynamic>, idx:Int):Dynamic {
		#if cpp
		return cpp.NativeArray.unsafeGet(consts.toData(), idx);
		#else
		return consts[idx];
		#end
	}

	static inline function ktget(constTags:Vector<Int>, idx:Int):Int {
		#if cpp
		return cpp.NativeArray.unsafeGet(constTags.toData(), idx);
		#else
		return constTags[idx];
		#end
	}

	static inline function kiget(constInts:Vector<Int>, idx:Int):Int {
		#if cpp
		return cpp.NativeArray.unsafeGet(constInts.toData(), idx);
		#else
		return constInts[idx];
		#end
	}

	static inline function kfget(constFloats:Vector<Float>, idx:Int):Float {
		#if cpp
		return cpp.NativeArray.unsafeGet(constFloats.toData(), idx);
		#else
		return constFloats[idx];
		#end
	}

	static inline function nget(names:Vector<String>, idx:Int):String {
		#if cpp
		return cpp.NativeArray.unsafeGet(names.toData(), idx);
		#else
		return names[idx];
		#end
	}

	static inline function tget(tags:Array<Int>, idx:Int):Int {
		#if cpp
		return cpp.NativeArray.unsafeGet(tags, idx);
		#else
		return tags[idx];
		#end
	}

	static inline function tset(tags:Array<Int>, idx:Int, v:Int):Void {
		#if cpp
		cpp.NativeArray.unsafeSet(tags, idx, v);
		#else
		tags[idx] = v;
		#end
	}

	static inline function iget(iregs:Array<Int>, idx:Int):Int {
		#if cpp
		return cpp.NativeArray.unsafeGet(iregs, idx);
		#else
		return iregs[idx];
		#end
	}

	static inline function iset(iregs:Array<Int>, idx:Int, v:Int):Void {
		#if cpp
		cpp.NativeArray.unsafeSet(iregs, idx, v);
		#else
		iregs[idx] = v;
		#end
	}

	static inline function fget(fregs:Array<Float>, idx:Int):Float {
		#if cpp
		return cpp.NativeArray.unsafeGet(fregs, idx);
		#else
		return fregs[idx];
		#end
	}

	static inline function fset(fregs:Array<Float>, idx:Int, v:Float):Void {
		#if cpp
		cpp.NativeArray.unsafeSet(fregs, idx, v);
		#else
		fregs[idx] = v;
		#end
	}

	static inline function dget(regs:Array<Dynamic>, idx:Int):Dynamic {
		#if cpp
		return cpp.NativeArray.unsafeGet(regs, idx);
		#else
		return regs[idx];
		#end
	}

	static inline function dset(regs:Array<Dynamic>, idx:Int, v:Dynamic):Void {
		#if cpp
		cpp.NativeArray.unsafeSet(regs, idx, v);
		#else
		regs[idx] = v;
		#end
	}

	static inline function setInt(tags:Array<Int>, iregs:Array<Int>, idx:Int, v:Int):Void {
		tset(tags, idx, 1);
		iset(iregs, idx, v);
	}

	static inline function setFloat(tags:Array<Int>, fregs:Array<Float>, idx:Int, v:Float):Void {
		tset(tags, idx, 2);
		fset(fregs, idx, v);
	}

	static inline function setDyn(tags:Array<Int>, regs:Array<Dynamic>, idx:Int, v:Dynamic):Void {
		tset(tags, idx, 0);
		dset(regs, idx, v);
	}

	static inline function setAuto(tags:Array<Int>, iregs:Array<Int>, fregs:Array<Float>, regs:Array<Dynamic>, idx:Int, v:Dynamic):Void {
		#if cpp
		if (v == null) {
			tset(tags, idx, 0);
			dset(regs, idx, null);
		} else {
			var ot:Int = untyped v.__GetType();
			if (ot == cpp.ObjectType.vtInt) {
				tset(tags, idx, 1);
				iset(iregs, idx, v);
			} else if (ot == cpp.ObjectType.vtFloat) {
				tset(tags, idx, 2);
				fset(fregs, idx, v);
			} else {
				tset(tags, idx, 0);
				dset(regs, idx, v);
			}
		}
		#else
		if (v == null) {
			tset(tags, idx, 0);
			dset(regs, idx, null);
		} else if (v is Int) {
			tset(tags, idx, 1);
			iset(iregs, idx, Std.int(v));
		} else if (v is Float) {
			tset(tags, idx, 2);
			fset(fregs, idx, (v : Float));
		} else {
			tset(tags, idx, 0);
			dset(regs, idx, v);
		}
		#end
	}

	static inline function getBoxed(tags:Array<Int>, iregs:Array<Int>, fregs:Array<Float>, regs:Array<Dynamic>, idx:Int):Dynamic {
		var t = tget(tags, idx);
		return if (t == 0) dget(regs, idx) else if (t == 1) (iget(iregs, idx) : Dynamic) else (fget(fregs, idx) : Dynamic);
	}

	static inline function getFloat(tags:Array<Int>, iregs:Array<Int>, fregs:Array<Float>, regs:Array<Dynamic>, idx:Int):Float {
		var t = tget(tags, idx);
		return if (t == 2) fget(fregs, idx) else if (t == 1) (iget(iregs, idx) : Float) else (dget(regs, idx) : Float);
	}

	static inline function getInt(tags:Array<Int>, iregs:Array<Int>, fregs:Array<Float>, regs:Array<Dynamic>, idx:Int):Int {
		var t = tget(tags, idx);
		return if (t == 1) iget(iregs, idx) else if (t == 2) Std.int(fget(fregs, idx)) else (dget(regs, idx) : Int);
	}

	static inline function copySlot(
		dt:Array<Int>, di:Array<Int>, df:Array<Float>, dd:Array<Dynamic>, dst:Int,
		st:Array<Int>, si:Array<Int>, sf:Array<Float>, sd:Array<Dynamic>, src:Int
	):Void {
		var t = tget(st, src);
		tset(dt, dst, t);
		if (t == 1) iset(di, dst, iget(si, src));
		else if (t == 2) fset(df, dst, fget(sf, src));
		else dset(dd, dst, dget(sd, src));
	}

	static function vmError(interp:Interp, proto:Proto, pc:Int, err:#if hscriptPos ErrorDef #else Error #end):Dynamic {
		#if hscriptPos
		var e = new Error(err, 0, 0, proto.origin, proto.getLine(pc));
		#else
		var e = err;
		#end
		throw e;
		return null;
	}

	static inline function unwrapCustomClass(v:Dynamic):Dynamic {
		if (v is CustomClass && (cast v : CustomClass).hasSuperClass) {
			return (cast v : CustomClass).getSuperclass();
		}
		return v;
	}

	// ---- Pooled 1..4-arg native call buffers ----
	static inline function acquireArgs(interp:Interp, tags:Array<Int>, iregs:Array<Int>, fregs:Array<Float>, regs:Array<Dynamic>, start:Int, argc:Int):Array<Dynamic> {
		if (argc == 0) return EMPTY_ARGS;
		var args:Array<Dynamic> = switch (argc) {
			case 1: interp._vmArgsPool1.length > 0 ? interp._vmArgsPool1.pop() : [null];
			case 2: interp._vmArgsPool2.length > 0 ? interp._vmArgsPool2.pop() : [null, null];
			case 3: interp._vmArgsPool3.length > 0 ? interp._vmArgsPool3.pop() : [null, null, null];
			case 4: interp._vmArgsPool4.length > 0 ? interp._vmArgsPool4.pop() : [null, null, null, null];
			default:
				var a = new Array<Dynamic>();
				#if cpp
				cpp.NativeArray.setSize(a, argc);
				#else
				a.resize(argc);
				#end
				a;
		};
		for (i in 0...argc) {
			var t = tget(tags, start + i);
			var v:Dynamic = if (t == 1) (iget(iregs, start + i) : Dynamic) else if (t == 2) (fget(fregs, start + i) : Dynamic) else unwrapCustomClass(dget(regs, start + i));
			dset(args, i, v);
		}
		return args;
	}

	static inline function releaseArgs(interp:Interp, args:Array<Dynamic>, argc:Int):Void {
		if (argc == 0 || argc > 4 || args.length != argc) return;
		for (i in 0...argc) dset(args, i, null);
		switch (argc) {
			case 1: if (interp._vmArgsPool1.length < 16) interp._vmArgsPool1.push(args);
			case 2: if (interp._vmArgsPool2.length < 16) interp._vmArgsPool2.push(args);
			case 3: if (interp._vmArgsPool3.length < 16) interp._vmArgsPool3.push(args);
			case 4: if (interp._vmArgsPool4.length < 16) interp._vmArgsPool4.push(args);
			default:
		}
	}

	static function buildMapFromFrame(tags:Array<Int>, iregs:Array<Int>, fregs:Array<Float>, regs:Array<Dynamic>, base:Int, count:Int, keyHint:Int):Dynamic {
		var isAllString = true;
		var isAllInt = true;
		var isAllObject = true;
		var isAllEnum = true;
		for (i in 0...count) {
			var kt = tget(tags, base + i * 2);
			if (kt == 1) {
				isAllString = false;
				isAllObject = false;
				isAllEnum = false;
			} else if (kt == 2) {
				isAllString = false;
				isAllInt = false;
				isAllObject = false;
				isAllEnum = false;
			} else {
				var k:Dynamic = dget(regs, base + i * 2);
				if (isAllString && !(k is String)) isAllString = false;
				if (isAllInt && !(k is Int)) isAllInt = false;
				if (isAllObject && !Reflect.isObject(k)) isAllObject = false;
				if (isAllEnum && !Reflect.isEnumValue(k)) isAllEnum = false;
			}
		}
		if (keyHint != 0) {
			isAllString = isAllString && (keyHint == 1);
			isAllInt = isAllInt && (keyHint == 2);
			isAllEnum = isAllEnum && (keyHint == 3);
			isAllObject = isAllObject && (keyHint == 4);
			if (!isAllString && !isAllInt && !isAllObject && !isAllEnum) {
				isAllObject = true;
			}
		}
		var map:IMap<Dynamic, Dynamic> = if (isAllInt)
			new haxe.ds.IntMap<Dynamic>();
		else if (isAllString)
			new haxe.ds.StringMap<Dynamic>();
		else if (isAllEnum)
			new haxe.ds.EnumValueMap<Dynamic, Dynamic>();
		else if (isAllObject)
			new haxe.ds.ObjectMap<Dynamic, Dynamic>();
		else
			throw 'Unknown Type Key';

		for (i in 0...count) {
			map.set(
				getBoxed(tags, iregs, fregs, regs, base + i * 2),
				getBoxed(tags, iregs, fregs, regs, base + i * 2 + 1)
			);
		}
		return map;
	}

	static function checkIsTypeVal(v:Dynamic, target:Dynamic):Bool {
		if (target == null) return false;
		if (v is CustomClass && target is CustomClassHandler) {
			return (cast v : CustomClass).className == (cast target : CustomClassHandler).name;
		}
		return Std.isOfType(v, target);
	}

	/** Slow path for OP_GET_GLOBAL: resolves and populates per-Proto inline cache. */
	static function resolveGlobalSlow(interp:Interp, ic:ProtoInlineCache, nameIdx:Int, id:String, doException:Bool):Dynamic {
		var v = interp.resolveGlobal(id, doException);
		if (interp.cacheValid && !interp.inCustomClass) {
			var loc = interp.variableCache.getCache(id);
			if (loc != null) {
				switch (loc) {
					case VLocal:
						if (!(v is Property)) {
							if (v != null && (Std.isOfType(v, Class) || Std.isOfType(v, Enum))) {
								tset(ic.gKinds, nameIdx, GlobalCacheKind.G_CONST_VAL);
								dset(ic.gValues, nameIdx, v);
							} else {
								tset(ic.gKinds, nameIdx, GlobalCacheKind.G_LOCAL);
							}
						} else {
							tset(ic.gKinds, nameIdx, GlobalCacheKind.G_SLOW);
						}
					case VPublic:
						tset(ic.gKinds, nameIdx, (v is Property) ? GlobalCacheKind.G_SLOW : GlobalCacheKind.G_PUBLIC);
					case VStatic:
						tset(ic.gKinds, nameIdx, (v is Property) ? GlobalCacheKind.G_SLOW : GlobalCacheKind.G_STATIC);
					case VScriptObject:
						tset(ic.gKinds, nameIdx, GlobalCacheKind.G_SCRIPT_OBJ);
					default:
						tset(ic.gKinds, nameIdx, GlobalCacheKind.G_SLOW);
				}
			}
		}
		return v;
	}

	/** Entrypoint when called from Haxe (Array<Dynamic> args). */
	static function execFromHaxe(interp:Interp, proto:Proto, upvalues:Null<Vector<UpvalueCell>>, args:Null<Array<Dynamic>>, argc:Int):Void {
		final frameSize = proto.maxRegs;
		final frame = allocFrame(interp, frameSize);
		final tags = frame.tags;
		final iregs = frame.iregs;
		final fregs = frame.fregs;
		final regs = frame.regs;

		final pCount = proto.paramCount;
		if (pCount > 0) {
			final pCell = proto.paramIsCell;
			if (argc == pCount || !proto.hasOpt) {
				final copyLen = argc < pCount ? argc : pCount;
				for (i in 0...copyLen) {
					var val = dget(args, i);
					if (pCell[i]) setDyn(tags, regs, i, ({val: val} : UpvalueCell));
					else setAuto(tags, iregs, fregs, regs, i, val);
				}
				for (i in copyLen...pCount) {
					if (pCell[i]) setDyn(tags, regs, i, ({val: null} : UpvalueCell));
					else setDyn(tags, regs, i, null);
				}
			} else {
				final pOpt = proto.paramOpt;
				var extraParams = argc - proto.minParams;
				var pos = 0;
				for (i in 0...pCount) {
					var val:Dynamic;
					if (pOpt[i]) {
						if (extraParams > 0) {
							val = dget(args, pos++);
							extraParams--;
						} else {
							val = null;
						}
					} else {
						val = pos < argc ? dget(args, pos++) : null;
					}
					if (pCell[i]) setDyn(tags, regs, i, ({val: val} : UpvalueCell));
					else setAuto(tags, iregs, fregs, regs, i, val);
				}
			}
		}

		runFrame(interp, proto, upvalues, frame, frameSize);
	}

	/** Entrypoint for zero-alloc unboxed VM-to-VM calls! */
	static function execFromVm(
		interp:Interp,
		proto:Proto,
		upvalues:Null<Vector<UpvalueCell>>,
		srcFrame:VmFrame,
		argStart:Int,
		argc:Int
	):Void {
		final frameSize = proto.maxRegs;
		final frame = allocFrame(interp, frameSize);
		final tags = frame.tags;
		final iregs = frame.iregs;
		final fregs = frame.fregs;
		final regs = frame.regs;
		final st = srcFrame.tags;
		final si = srcFrame.iregs;
		final sf = srcFrame.fregs;
		final sd = srcFrame.regs;

		final pCount = proto.paramCount;
		if (pCount > 0) {
			final pCell = proto.paramIsCell;
			if (argc == pCount || !proto.hasOpt) {
				final copyLen = argc < pCount ? argc : pCount;
				for (i in 0...copyLen) {
					if (pCell[i]) {
						setDyn(tags, regs, i, ({val: getBoxed(st, si, sf, sd, argStart + i)} : UpvalueCell));
					} else {
						copySlot(tags, iregs, fregs, regs, i, st, si, sf, sd, argStart + i);
					}
				}
				for (i in copyLen...pCount) {
					if (pCell[i]) setDyn(tags, regs, i, ({val: null} : UpvalueCell));
					else setDyn(tags, regs, i, null);
				}
			} else {
				final pOpt = proto.paramOpt;
				var extraParams = argc - proto.minParams;
				var pos = 0;
				for (i in 0...pCount) {
					var hasArg = false;
					var srcIdx = 0;
					if (pOpt[i]) {
						if (extraParams > 0) {
							srcIdx = argStart + pos++;
							extraParams--;
							hasArg = true;
						}
					} else if (pos < argc) {
						srcIdx = argStart + pos++;
						hasArg = true;
					} else {
						pos++;
					}
					if (pCell[i]) {
						setDyn(tags, regs, i, ({val: hasArg ? getBoxed(st, si, sf, sd, srcIdx) : null} : UpvalueCell));
					} else if (hasArg) {
						copySlot(tags, iregs, fregs, regs, i, st, si, sf, sd, srcIdx);
					} else {
						setDyn(tags, regs, i, null);
					}
				}
			}
		}

		runFrame(interp, proto, upvalues, frame, frameSize);
	}

	/** Dispatches either directly into the zero-try/catch hot loop or via the tryTable wrapper. */
	static function runFrame(interp:Interp, proto:Proto, upvalues:Null<Vector<UpvalueCell>>, frame:VmFrame, frameSize:Int):Void {
		final prevProto = interp._vmProto;
		final prevPc = interp._vmPc;
		if (prevProto == null) interp._vmErrProto = null;
		final ic = interp.getProtoIc(proto);
		interp._vmProto = proto;

		final tryTable = proto.tryTable;
		if (tryTable.length == 0) {
			try {
				execLoop(interp, proto, upvalues, frame, ic, 0);
			} catch (err:Dynamic) {
				if (interp._vmErrProto == null) {
					interp._vmErrProto = proto;
					interp._vmErrPc = interp._vmPc;
				}
				interp._vmProto = prevProto;
				interp._vmPc = prevPc;
				releaseFrame(interp, frame, frameSize);
				#if hl
				hl.Api.rethrow(err);
				#elseif cpp
				cpp.Lib.rethrow(err);
				#else
				throw err;
				#end
			}
			interp._vmProto = prevProto;
			interp._vmPc = prevPc;
			releaseFrame(interp, frame, frameSize);
			return;
		}

		var startPc = 0;
		while (true) {
			try {
				execLoop(interp, proto, upvalues, frame, ic, startPc);
				interp._vmProto = prevProto;
				interp._vmPc = prevPc;
				releaseFrame(interp, frame, frameSize);
				return;
			} catch (err:Dynamic) {
				final failPc = interp._vmPc;
				var caught = false;
				for (i in 0...tryTable.length) {
					var h = tryTable[i];
					if (failPc >= h.startPc && failPc < h.endPc) {
						if (h.isBypassCleanup) {
							interp.isBypassAccessor = h.savedBypass;
						} else {
							setAuto(frame.tags, frame.iregs, frame.fregs, frame.regs, h.errReg, err);
							interp._vmErrProto = null;
							startPc = h.catchPc;
							caught = true;
							break;
						}
					}
				}
				if (caught) continue;
				if (interp._vmErrProto == null) {
					interp._vmErrProto = proto;
					interp._vmErrPc = failPc;
				}
				interp._vmProto = prevProto;
				interp._vmPc = prevPc;
				releaseFrame(interp, frame, frameSize);
				#if hl
				hl.Api.rethrow(err);
				#elseif cpp
				cpp.Lib.rethrow(err);
				#else
				throw err;
				#end
			}
		}
	}

	/**
	 * Tight bytecode dispatch loop — ZERO try/catch inside!
	 * Writes return value directly to interp._vmRet* (unboxed!).
	 */
	#if !debug
	@:noDebug
	#end
	static function execLoop(
		interp:Interp,
		proto:Proto,
		upvalues:Null<Vector<UpvalueCell>>,
		frame:VmFrame,
		ic:ProtoInlineCache,
		startPc:Int
	):Void {
		final code = proto.code;
		final codeLen = code.length;
		final consts = proto.consts;
		final constTags = proto.constTags;
		final constInts = proto.constInts;
		final constFloats = proto.constFloats;
		final names = proto.names;

		final tags = frame.tags;
		final iregs = frame.iregs;
		final fregs = frame.fregs;
		final regs = frame.regs;
		final gKinds = ic.gKinds;
		final gValues = ic.gValues;
		final mObjs = ic.mObjs;
		final mFns = ic.mFns;

		var pc = startPc;

		while (pc < codeLen) {
			final ins = cget(code, pc++);
			final op:OpCode = cast (ins & 0xFF);
			switch (op) {
				case OP_NOP:

				case OP_MOVE:
					copySlot(tags, iregs, fregs, regs, (ins >>> 8) & 0xFF, tags, iregs, fregs, regs, (ins >>> 16) & 0xFF);

				case OP_LOAD_NULL:
					setDyn(tags, regs, (ins >>> 8) & 0xFF, null);

				case OP_LOAD_TRUE:
					setDyn(tags, regs, (ins >>> 8) & 0xFF, true);

				case OP_LOAD_FALSE:
					setDyn(tags, regs, (ins >>> 8) & 0xFF, false);

				case OP_LOAD_INT:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, ((ins >>> 16) & 0xFFFF) - 32768);

				case OP_LOAD_K:
					var a = (ins >>> 8) & 0xFF;
					var bx = (ins >>> 16) & 0xFFFF;
					var ct = ktget(constTags, bx);
					if (ct == 1) setInt(tags, iregs, a, kiget(constInts, bx));
					else if (ct == 2) setFloat(tags, fregs, a, kfget(constFloats, bx));
					else setDyn(tags, regs, a, kget(consts, bx));

				case OP_NEW_CELL:
					var b = (ins >>> 16) & 0xFF;
					var initVal:Dynamic = b == 255 ? null : getBoxed(tags, iregs, fregs, regs, b);
					setDyn(tags, regs, (ins >>> 8) & 0xFF, ({val: initVal} : UpvalueCell));

				case OP_GET_CELL:
					var cell:UpvalueCell = cast dget(regs, (ins >>> 16) & 0xFF);
					setAuto(tags, iregs, fregs, regs, (ins >>> 8) & 0xFF, cell.val);

				case OP_SET_CELL:
					var cell:UpvalueCell = cast dget(regs, (ins >>> 8) & 0xFF);
					cell.val = getBoxed(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF);

				case OP_GET_UPVAL:
					setAuto(tags, iregs, fregs, regs, (ins >>> 8) & 0xFF, upvalues[(ins >>> 16) & 0xFF].val);

				case OP_SET_UPVAL:
					upvalues[(ins >>> 8) & 0xFF].val = getBoxed(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF);

				case OP_GET_GLOBAL:
					var a = (ins >>> 8) & 0xFF;
					var nameIdx = (ins >>> 16) & 0xFFFF;
					var gk = tget(gKinds, nameIdx);
					if (gk == GlobalCacheKind.G_CONST_VAL) {
						setDyn(tags, regs, a, dget(gValues, nameIdx));
					} else if (gk == GlobalCacheKind.G_LOCAL) {
						setAuto(tags, iregs, fregs, regs, a, interp.variables.get(nget(names, nameIdx)));
					} else if (gk == GlobalCacheKind.G_SCRIPT_OBJ) {
						interp._vmPc = pc - 1;
						var id = nget(names, nameIdx);
						var obj = interp.scriptObject;
						setAuto(tags, iregs, fregs, regs, a, interp.isBypassAccessor ? UnsafeReflect.field(obj, id) : UnsafeReflect.getProperty(obj, id));
					} else if (gk == GlobalCacheKind.G_PUBLIC) {
						setAuto(tags, iregs, fregs, regs, a, interp.publicVariables.get(nget(names, nameIdx)));
					} else if (gk == GlobalCacheKind.G_STATIC) {
						setAuto(tags, iregs, fregs, regs, a, interp.staticVariables.get(nget(names, nameIdx)));
					} else if (gk == GlobalCacheKind.G_SLOW) {
						interp._vmPc = pc - 1;
						setAuto(tags, iregs, fregs, regs, a, interp.resolveGlobal(nget(names, nameIdx), true));
					} else {
						interp._vmPc = pc - 1;
						setAuto(tags, iregs, fregs, regs, a, resolveGlobalSlow(interp, ic, nameIdx, nget(names, nameIdx), true));
					}

				case OP_GET_GLOBAL_OPT:
					var a = (ins >>> 8) & 0xFF;
					var nameIdx = (ins >>> 16) & 0xFFFF;
					var gk = tget(gKinds, nameIdx);
					if (gk == GlobalCacheKind.G_CONST_VAL) {
						setDyn(tags, regs, a, dget(gValues, nameIdx));
					} else if (gk == GlobalCacheKind.G_LOCAL) {
						setAuto(tags, iregs, fregs, regs, a, interp.variables.get(nget(names, nameIdx)));
					} else {
						interp._vmPc = pc - 1;
						setAuto(tags, iregs, fregs, regs, a, interp.resolveGlobal(nget(names, nameIdx), false));
					}

				case OP_SET_GLOBAL:
					interp._vmPc = pc - 1;
					var a = (ins >>> 8) & 0xFF;
					var nameIdx = (ins >>> 16) & 0xFFFF;
					var id = nget(names, nameIdx);
					var val = getBoxed(tags, iregs, fregs, regs, a);
					var gk = tget(gKinds, nameIdx);
					if (gk == GlobalCacheKind.G_LOCAL) {
						interp.variables.set(id, val);
					} else if (gk == GlobalCacheKind.G_SCRIPT_OBJ && !interp.isBypassAccessor && interp._scriptObjectType != SObject) {
						#if cpp
						untyped __cpp__('{0}->__SetField({1}, {2}, ::hx::paccAlways)', interp.scriptObject, id, val);
						#else
						UnsafeReflect.setProperty(interp.scriptObject, id, val);
						#end
					} else {
						if (gk == GlobalCacheKind.G_CONST_VAL) {
							// Global function/const was overwritten -> invalidate global IC!
							interp._vmCacheVersion++;
							ic.reset(interp._vmCacheVersion);
						}
						var res = interp.assignGlobal(id, val);
						setAuto(tags, iregs, fregs, regs, a, res);
					}

				case OP_DEF_GLOBAL:
					var a = (ins >>> 8) & 0xFF;
					var nameIdx = (ins >>> 16) & 0xFFFF;
					var id = nget(names, nameIdx);
					var flags = cget(code, pc++);
					var val = getBoxed(tags, iregs, fregs, regs, a);
					interp.variableCache.removeCache(id);
					if (tget(gKinds, nameIdx) != 0) {
						interp._vmCacheVersion++;
						ic.reset(interp._vmCacheVersion);
					}
					var isPublic = (flags & 1) != 0;
					var isStatic = (flags & 2) != 0;
					var forceOverwriteStatic = (flags & 4) != 0;
					if (interp.allowStaticVariables && isStatic) {
						if (forceOverwriteStatic || !interp.staticVariables.exists(id))
							interp.staticVariables.set(id, val);
					} else if (interp.allowPublicVariables && isPublic) {
						interp.publicVariables.set(id, val);
					} else {
						interp.variables.set(id, val);
					}

				case OP_GET_FIELD_K:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var safe = ((ins >>> 24) & 0xFF) != 0;
					var fieldName = nget(names, cget(code, pc++));
					var obj = getBoxed(tags, iregs, fregs, regs, b);
					if (obj == null) {
						if (safe) {
							setDyn(tags, regs, a, null);
						} else {
							interp._vmPc = pc - 2;
							vmError(interp, proto, pc - 2, EInvalidAccess(fieldName));
						}
					} else if (!interp.useRedirects && !interp.isBypassAccessor && AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
						interp._vmPc = pc - 2;
						var v = UnsafeReflect.getProperty(obj, fieldName);
						if (v == null) {
							var cls = Type.getClass(obj);
							if (cls != null) v = UnsafeReflect.getProperty(cls, fieldName);
						}
						setAuto(tags, iregs, fregs, regs, a, v);
					} else {
						interp._vmPc = pc - 2;
						setAuto(tags, iregs, fregs, regs, a, interp.get(obj, fieldName));
					}

				case OP_GET_FIELD_PATH:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var flag = (ins >>> 24) & 0xFF;
					var fieldName = nget(names, cget(code, pc++));
					var fullPath = nget(names, cget(code, pc++));
					var obj = getBoxed(tags, iregs, fregs, regs, b);
					if (obj == null) {
						var cl = interp.variableCache.resolveFieldPathCache(fullPath);
						if (cl != null) {
							setDyn(tags, regs, a, cl);
						} else if (flag != 0) {
							setDyn(tags, regs, a, null);
						} else {
							interp._vmPc = pc - 3;
							vmError(interp, proto, pc - 3, EUnknownVariable(fullPath));
						}
					} else if (!interp.useRedirects && !interp.isBypassAccessor && AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
						interp._vmPc = pc - 3;
						var v = UnsafeReflect.getProperty(obj, fieldName);
						if (v == null) {
							var cls = Type.getClass(obj);
							if (cls != null) v = UnsafeReflect.getProperty(cls, fieldName);
						}
						setAuto(tags, iregs, fregs, regs, a, v);
					} else {
						interp._vmPc = pc - 3;
						setAuto(tags, iregs, fregs, regs, a, interp.get(obj, fieldName));
					}

				case OP_SET_FIELD_K:
					var objReg = (ins >>> 8) & 0xFF;
					var valReg = (ins >>> 16) & 0xFF;
					var safe = ((ins >>> 24) & 0xFF) != 0;
					var fieldName = nget(names, cget(code, pc++));
					var obj = getBoxed(tags, iregs, fregs, regs, objReg);
					if (obj == null) {
						if (safe) {
							setDyn(tags, regs, valReg, null);
						} else {
							interp._vmPc = pc - 2;
							vmError(interp, proto, pc - 2, EInvalidAccess(fieldName));
						}
					} else if (!interp.useRedirects && !interp.isBypassAccessor && AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
						interp._vmPc = pc - 2;
						var val = getBoxed(tags, iregs, fregs, regs, valReg);
						#if cpp
						untyped __cpp__('{0}->__SetField({1}, {2}, ::hx::paccAlways)', obj, fieldName, val);
						#else
						UnsafeReflect.setProperty(obj, fieldName, val);
						#end
						if (Std.isOfType(obj, Class)) {
							interp._vmCacheVersion++;
							ic.reset(interp._vmCacheVersion);
						}
					} else {
						interp._vmPc = pc - 2;
						var res = interp.set(obj, fieldName, getBoxed(tags, iregs, fregs, regs, valReg));
						setAuto(tags, iregs, fregs, regs, valReg, res);
					}

				case OP_GET_INDEX:
					interp._vmPc = pc - 1;
					var a = (ins >>> 8) & 0xFF;
					var arr:Dynamic = getBoxed(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF);
					var idxReg = (ins >>> 24) & 0xFF;
					if (arr is IMap) {
						setAuto(tags, iregs, fregs, regs, a, (cast arr : IMap<Dynamic, Dynamic>).get(getBoxed(tags, iregs, fregs, regs, idxReg)));
					} else if (tget(tags, idxReg) == 1) {
						setAuto(tags, iregs, fregs, regs, a, arr[iget(iregs, idxReg)]);
					} else {
						setAuto(tags, iregs, fregs, regs, a, arr[getBoxed(tags, iregs, fregs, regs, idxReg)]);
					}

				case OP_SET_INDEX:
					interp._vmPc = pc - 1;
					var arr:Dynamic = getBoxed(tags, iregs, fregs, regs, (ins >>> 8) & 0xFF);
					var idxReg = (ins >>> 16) & 0xFF;
					var val = getBoxed(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF);
					if (arr is IMap) {
						(cast arr : IMap<Dynamic, Dynamic>).set(getBoxed(tags, iregs, fregs, regs, idxReg), val);
					} else if (tget(tags, idxReg) == 1) {
						arr[iget(iregs, idxReg)] = val;
					} else {
						arr[getBoxed(tags, iregs, fregs, regs, idxReg)] = val;
					}

				// ---- Unboxed Numeric & Dynamic Arithmetic ----
				case OP_ADD:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					if (tb == 1 && tc == 1) {
						setInt(tags, iregs, a, iget(iregs, b) + iget(iregs, c));
					} else if (tb != 0 && tc != 0) {
						var f1:Float = tb == 2 ? fget(fregs, b) : (iget(iregs, b) : Float);
						var f2:Float = tc == 2 ? fget(fregs, c) : (iget(iregs, c) : Float);
						setFloat(tags, fregs, a, f1 + f2);
					} else {
						var v1:Dynamic = getBoxed(tags, iregs, fregs, regs, b);
						var v2:Dynamic = getBoxed(tags, iregs, fregs, regs, c);
						setAuto(tags, iregs, fregs, regs, a, v1 + v2);
					}

				case OP_SUB:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					if (tb == 2 && tc == 2) {
						setFloat(tags, fregs, a, fget(fregs, b) - fget(fregs, c));
					} else if (tb == 1 && tc == 1) {
						setFloat(tags, fregs, a, (iget(iregs, b) : Float) - (iget(iregs, c) : Float));
					} else {
						setFloat(tags, fregs, a, getFloat(tags, iregs, fregs, regs, b) - getFloat(tags, iregs, fregs, regs, c));
					}

				case OP_MUL:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					if (tb == 2 && tc == 2) {
						setFloat(tags, fregs, a, fget(fregs, b) * fget(fregs, c));
					} else if (tb == 1 && tc == 1) {
						setFloat(tags, fregs, a, (iget(iregs, b) : Float) * (iget(iregs, c) : Float));
					} else {
						setFloat(tags, fregs, a, getFloat(tags, iregs, fregs, regs, b) * getFloat(tags, iregs, fregs, regs, c));
					}

				case OP_DIV:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					setFloat(tags, fregs, a, getFloat(tags, iregs, fregs, regs, b) / getFloat(tags, iregs, fregs, regs, c));

				case OP_MOD:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					if (tb == 1 && tc == 1) {
						setInt(tags, iregs, a, iget(iregs, b) % iget(iregs, c));
					} else {
						setFloat(tags, fregs, a, getFloat(tags, iregs, fregs, regs, b) % getFloat(tags, iregs, fregs, regs, c));
					}

				case OP_BAND:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF) & getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF));

				case OP_BOR:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF) | getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF));

				case OP_BXOR:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF) ^ getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF));

				case OP_SHL:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF) << getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF));

				case OP_SHR:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF) >> getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF));

				case OP_USHR:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF) >>> getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF));

				case OP_EQ:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var eq:Bool = if (tb == 1 && tc == 1) iget(iregs, b) == iget(iregs, c)
						else if (tb != 0 && tc != 0) getFloat(tags, iregs, fregs, regs, b) == getFloat(tags, iregs, fregs, regs, c)
						else getBoxed(tags, iregs, fregs, regs, b) == getBoxed(tags, iregs, fregs, regs, c);
					setDyn(tags, regs, a, eq);

				case OP_NEQ:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var neq:Bool = if (tb == 1 && tc == 1) iget(iregs, b) != iget(iregs, c)
						else if (tb != 0 && tc != 0) getFloat(tags, iregs, fregs, regs, b) != getFloat(tags, iregs, fregs, regs, c)
						else getBoxed(tags, iregs, fregs, regs, b) != getBoxed(tags, iregs, fregs, regs, c);
					setDyn(tags, regs, a, neq);

				case OP_LT:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var lt:Bool = if (tb == 1 && tc == 1) iget(iregs, b) < iget(iregs, c)
						else if (tb != 0 && tc != 0) getFloat(tags, iregs, fregs, regs, b) < getFloat(tags, iregs, fregs, regs, c)
						else getBoxed(tags, iregs, fregs, regs, b) < getBoxed(tags, iregs, fregs, regs, c);
					setDyn(tags, regs, a, lt);

				case OP_LTE:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var lte:Bool = if (tb == 1 && tc == 1) iget(iregs, b) <= iget(iregs, c)
						else if (tb != 0 && tc != 0) getFloat(tags, iregs, fregs, regs, b) <= getFloat(tags, iregs, fregs, regs, c)
						else getBoxed(tags, iregs, fregs, regs, b) <= getBoxed(tags, iregs, fregs, regs, c);
					setDyn(tags, regs, a, lte);

				case OP_GT:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var gt:Bool = if (tb == 1 && tc == 1) iget(iregs, b) > iget(iregs, c)
						else if (tb != 0 && tc != 0) getFloat(tags, iregs, fregs, regs, b) > getFloat(tags, iregs, fregs, regs, c)
						else getBoxed(tags, iregs, fregs, regs, b) > getBoxed(tags, iregs, fregs, regs, c);
					setDyn(tags, regs, a, gt);

				case OP_GTE:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var gte:Bool = if (tb == 1 && tc == 1) iget(iregs, b) >= iget(iregs, c)
						else if (tb != 0 && tc != 0) getFloat(tags, iregs, fregs, regs, b) >= getFloat(tags, iregs, fregs, regs, c)
						else getBoxed(tags, iregs, fregs, regs, b) >= getBoxed(tags, iregs, fregs, regs, c);
					setDyn(tags, regs, a, gte);

				case OP_ADD_INT_K:
					var a = (ins >>> 8) & 0xFF;
					var delta = ((ins >>> 16) & 0xFFFF) - 32768;
					var ta = tget(tags, a);
					if (ta == 1) {
						iset(iregs, a, iget(iregs, a) + delta);
					} else if (ta == 2) {
						fset(fregs, a, fget(fregs, a) + delta);
					} else {
						setAuto(tags, iregs, fregs, regs, a, dget(regs, a) + delta);
					}

				case OP_IS_TYPE:
					var a = (ins >>> 8) & 0xFF;
					setDyn(tags, regs, a, checkIsTypeVal(getBoxed(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF), getBoxed(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF)));

				case OP_IS_PRIM:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var tb = tget(tags, b);
					var kind = (ins >>> 24) & 0xFF;
					var res:Bool = if (tb == 1) {
						(kind == 0 || kind == 1 || kind == 4);
					} else if (tb == 2) {
						var fv = fget(fregs, b);
						if (kind == 1 || kind == 4) true
						else if (kind == 0) Std.isOfType(fv, Int)
						else false;
					} else {
						var v:Dynamic = dget(regs, b);
						switch (kind) {
							case 0: Std.isOfType(v, Int);
							case 1: Std.isOfType(v, Float);
							case 2: Std.isOfType(v, Bool);
							case 3: Std.isOfType(v, String);
							case 4: Std.isOfType(v, Dynamic);
							case 5: Std.isOfType(v, Class);
							case 6: Std.isOfType(v, IMap);
							default: false;
						};
					};
					setDyn(tags, regs, a, res);

				case OP_NEW_INT_ITER:
					setDyn(tags, regs, (ins >>> 8) & 0xFF, new IntIterator(getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF), getInt(tags, iregs, fregs, regs, (ins >>> 24) & 0xFF)));

				case OP_NOT:
					var b = (ins >>> 16) & 0xFF;
					var res = tget(tags, b) != 0 ? true : (dget(regs, b) != true);
					setDyn(tags, regs, (ins >>> 8) & 0xFF, res);

				case OP_NEG:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var tb = tget(tags, b);
					if (tb == 1) setInt(tags, iregs, a, -iget(iregs, b));
					else if (tb == 2) setFloat(tags, fregs, a, -fget(fregs, b));
					else setFloat(tags, fregs, a, -(dget(regs, b) : Float));

				case OP_BNOT:
					setInt(tags, iregs, (ins >>> 8) & 0xFF, ~getInt(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF));

				case OP_TO_BOOL:
					var b = (ins >>> 16) & 0xFF;
					var res = tget(tags, b) != 0 ? false : (dget(regs, b) == true);
					setDyn(tags, regs, (ins >>> 8) & 0xFF, res);

				case OP_JMP:
					pc += ((ins >>> 16) & 0xFFFF) - 32768;

				case OP_JMP_FALSE:
					var a = (ins >>> 8) & 0xFF;
					if (tget(tags, a) != 0 || dget(regs, a) != true)
						pc += ((ins >>> 16) & 0xFFFF) - 32768;

				case OP_JMP_TRUE:
					var a = (ins >>> 8) & 0xFF;
					if (tget(tags, a) == 0 && dget(regs, a) == true)
						pc += ((ins >>> 16) & 0xFFFF) - 32768;

				case OP_JMP_NULL:
					var a = (ins >>> 8) & 0xFF;
					if (tget(tags, a) == 0 && dget(regs, a) == null)
						pc += ((ins >>> 16) & 0xFFFF) - 32768;

				case OP_JMP_NOT_NULL:
					var a = (ins >>> 8) & 0xFF;
					if (tget(tags, a) != 0 || dget(regs, a) != null)
						pc += ((ins >>> 16) & 0xFFFF) - 32768;

				// ---- Fused unboxed compare-and-jump ----
				case OP_JMP_CMP:
					var flags = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					var c = (ins >>> 24) & 0xFF;
					var offset = cget(code, pc++);
					var tb = tget(tags, b);
					var tc = tget(tags, c);
					var cmpKind = flags & 7;
					var jumpOnTrue = (flags & 8) != 0;
					var cond:Bool = if (tb == 1 && tc == 1) {
						var i1 = iget(iregs, b);
						var i2 = iget(iregs, c);
						switch (cmpKind) {
							case 0: i1 == i2;
							case 1: i1 != i2;
							case 2: i1 < i2;
							case 3: i1 <= i2;
							case 4: i1 > i2;
							default: i1 >= i2;
						};
					} else if (tb != 0 && tc != 0) {
						var f1:Float = tb == 2 ? fget(fregs, b) : (iget(iregs, b) : Float);
						var f2:Float = tc == 2 ? fget(fregs, c) : (iget(iregs, c) : Float);
						switch (cmpKind) {
							case 0: f1 == f2;
							case 1: f1 != f2;
							case 2: f1 < f2;
							case 3: f1 <= f2;
							case 4: f1 > f2;
							default: f1 >= f2;
						};
					} else {
						var v1:Dynamic = getBoxed(tags, iregs, fregs, regs, b);
						var v2:Dynamic = getBoxed(tags, iregs, fregs, regs, c);
						switch (cmpKind) {
							case 0: v1 == v2;
							case 1: v1 != v2;
							case 2: v1 < v2;
							case 3: v1 <= v2;
							case 4: v1 > v2;
							default: v1 >= v2;
						};
					};
					if (cond == jumpOnTrue) pc += offset;

				// ---- Unboxed native integer for-loop ----
				case OP_FOR_INT_PREP:
					var a = (ins >>> 8) & 0xFF;
					var startVal = getInt(tags, iregs, fregs, regs, a);
					var endVal = getInt(tags, iregs, fregs, regs, a + 1);
					setInt(tags, iregs, a, startVal);
					setInt(tags, iregs, a + 1, endVal);
					if (startVal >= endVal) {
						pc += ((ins >>> 16) & 0xFFFF) - 32768;
					}

				case OP_FOR_INT_STEP:
					var a = (ins >>> 8) & 0xFF;
					var nextVal = iget(iregs, a) + 1;
					iset(iregs, a, nextVal);
					if (nextVal < iget(iregs, a + 1)) {
						pc += ((ins >>> 16) & 0xFFFF) - 32768;
					}

				case OP_ITER_INIT:
					var a = (ins >>> 8) & 0xFF;
					var isKv = ((ins >>> 16) & 0xFF) != 0;
					var obj = getBoxed(tags, iregs, fregs, regs, a);
					if (obj is Array) {
						setDyn(tags, regs, a, obj);
						setInt(tags, iregs, a + 1, 0);
					} else {
						interp._vmPc = pc - 1;
						var it = interp.makeIterator(obj, isKv);
						setDyn(tags, regs, a, it);
						setInt(tags, iregs, a + 1, -1);
					}

				case OP_ITER_NEXT:
					var a = (ins >>> 8) & 0xFF;
					var idx = iget(iregs, a + 1);
					if (idx >= 0) {
						var arr:Array<Dynamic> = cast dget(regs, a);
						if (idx < arr.length) {
							setAuto(tags, iregs, fregs, regs, a + 2, dget(arr, idx));
							iset(iregs, a + 1, idx + 1);
						} else {
							pc += ((ins >>> 16) & 0xFFFF) - 32768;
						}
					} else {
						interp._vmPc = pc - 1;
						var it:Iterator<Dynamic> = cast dget(regs, a);
						if (it.hasNext()) {
							setAuto(tags, iregs, fregs, regs, a + 2, it.next());
						} else {
							pc += ((ins >>> 16) & 0xFFFF) - 32768;
						}
					}

				case OP_ITER_NEXT_KV:
					var a = (ins >>> 8) & 0xFF;
					var idx = iget(iregs, a + 1);
					if (idx >= 0) {
						var arr:Array<Dynamic> = cast dget(regs, a);
						if (idx < arr.length) {
							setInt(tags, iregs, a + 2, idx);
							setAuto(tags, iregs, fregs, regs, a + 3, dget(arr, idx));
							iset(iregs, a + 1, idx + 1);
						} else {
							pc += ((ins >>> 16) & 0xFFFF) - 32768;
						}
					} else {
						interp._vmPc = pc - 1;
						var it:Iterator<Dynamic> = cast dget(regs, a);
						if (it.hasNext()) {
							var pair:Dynamic = it.next();
							setAuto(tags, iregs, fregs, regs, a + 2, pair.key);
							setAuto(tags, iregs, fregs, regs, a + 3, pair.value);
						} else {
							pc += ((ins >>> 16) & 0xFFFF) - 32768;
						}
					}

				case OP_CALL:
					interp._vmPc = pc - 1;
					var dst = (ins >>> 8) & 0xFF;
					var base = (ins >>> 16) & 0xFF;
					var callArgc = (ins >>> 24) & 0xFF;
					var fn = getBoxed(tags, iregs, fregs, regs, base);
					var vc = fn != null ? interp._vmClosures.get(fn) : null;
					if (vc != null) {
						var cProto = vc.proto;
						if (callArgc < cProto.minParams) {
							var str = "Invalid number of parameters. Got " + callArgc + ", required " + cProto.minParams;
							if (cProto.name != null) str += " for function '" + cProto.name + "'";
							vmError(interp, proto, pc - 1, ECustom(str));
						}
						execFromVm(vc.interp, cProto, vc.upvalues, frame, base + 1, callArgc);
						interp._vmProto = proto;
						var rt = vc.interp._vmRetTag;
						if (rt == 1) setInt(tags, iregs, dst, vc.interp._vmRetInt);
						else if (rt == 2) setFloat(tags, fregs, dst, vc.interp._vmRetFloat);
						else {
							setDyn(tags, regs, dst, vc.interp._vmRetDyn);
							vc.interp._vmRetDyn = null;
						}
					} else {
						var args = acquireArgs(interp, tags, iregs, fregs, regs, base + 1, callArgc);
						var res = interp.call(null, fn, args);
						#if cpp
						if (fn != null && (untyped fn.__ArgCount() : Int) >= 0) releaseArgs(interp, args, callArgc);
						#else
						if (!(res is HEnumValue)) releaseArgs(interp, args, callArgc);
						#end
						interp._vmProto = proto;
						setAuto(tags, iregs, fregs, regs, dst, res);
					}

				case OP_CALL_METHOD:
					interp._vmPc = pc - 1;
					var dst = (ins >>> 8) & 0xFF;
					var base = (ins >>> 16) & 0xFF;
					var callArgc = (ins >>> 24) & 0xFF;
					var raw = cget(code, pc++);
					var icSlot = cget(code, pc++);
					var safe = (raw & (1 << 30)) != 0;
					var methodName = nget(names, raw & 0x3FFFFFFF);
					var obj = getBoxed(tags, iregs, fregs, regs, base);
					if (obj == null) {
						if (safe) {
							setDyn(tags, regs, dst, null);
						} else {
							vmError(interp, proto, pc - 3, EInvalidAccess(methodName));
						}
					} else {
						var args = acquireArgs(interp, tags, iregs, fregs, regs, base + 1, callArgc);
						var res:Dynamic;
						var calledFn:Dynamic = null;
						if (!interp.inCustomClass && !interp.usingHandler.hasUsingEntries && !interp.useRedirects && !interp.isBypassAccessor) {
							if (dget(mObjs, icSlot) == obj) {
								calledFn = dget(mFns, icSlot);
								res = UnsafeReflect.callMethodSafe(obj, calledFn, args);
							} else if (AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
								calledFn = UnsafeReflect.getProperty(obj, methodName);
								if (calledFn == null) {
									var cls = Type.getClass(obj);
									if (cls != null) calledFn = UnsafeReflect.getProperty(cls, methodName);
								} else if (Std.isOfType(obj, Class)) {
									dset(mObjs, icSlot, obj);
									dset(mFns, icSlot, calledFn);
								}
								res = UnsafeReflect.callMethodSafe(obj, calledFn, args);
							} else {
								res = interp.fcall(obj, methodName, args);
							}
						} else {
							res = interp.fcall(obj, methodName, args);
						}
						#if cpp
						if (calledFn != null && (untyped calledFn.__ArgCount() : Int) >= 0) releaseArgs(interp, args, callArgc);
						#else
						if (!(res is HEnumValue)) releaseArgs(interp, args, callArgc);
						#end
						interp._vmProto = proto;
						setAuto(tags, iregs, fregs, regs, dst, res);
					}

				case OP_NEW:
					interp._vmPc = pc - 1;
					var dst = (ins >>> 8) & 0xFF;
					var base = (ins >>> 16) & 0xFF;
					var callArgc = (ins >>> 24) & 0xFF;
					var className = nget(names, cget(code, pc++));
					var args = acquireArgs(interp, tags, iregs, fregs, regs, base, callArgc);
					var res = interp.cnew(className, args);
					releaseArgs(interp, args, callArgc);
					interp._vmProto = proto;
					setAuto(tags, iregs, fregs, regs, dst, res);

				case OP_CLOSURE:
					var dst = (ins >>> 8) & 0xFF;
					var childProto = proto.protos[(ins >>> 16) & 0xFFFF];
					var uvDescs = childProto.upvalues;
					var childUpvals:Vector<UpvalueCell> = null;
					if (uvDescs.length > 0) {
						childUpvals = new Vector<UpvalueCell>(uvDescs.length);
						for (i in 0...uvDescs.length) {
							var d = uvDescs[i];
							childUpvals[i] = d.isLocal ? cast dget(regs, d.index) : upvalues[d.index];
						}
					}
					var vc = new VmClosure(childProto, childUpvals, interp);
					setDyn(tags, regs, dst, wrapClosure(vc));

				case OP_RETURN:
					var a = (ins >>> 8) & 0xFF;
					var ta = tget(tags, a);
					interp._vmRetTag = ta;
					if (ta == 1) interp._vmRetInt = iget(iregs, a);
					else if (ta == 2) interp._vmRetFloat = fget(fregs, a);
					else interp._vmRetDyn = dget(regs, a);
					return;

				case OP_RETURN_NULL:
					interp._vmRetTag = 0;
					interp._vmRetDyn = null;
					return;

				case OP_NEW_ARRAY:
					var dst = (ins >>> 8) & 0xFF;
					var base = (ins >>> 16) & 0xFF;
					var count = (ins >>> 24) & 0xFF;
					var a = new Array<Dynamic>();
					#if cpp
					if (count > 0) untyped __cpp__('{0}->reserve({1})', a, count);
					#end
					for (i in 0...count) {
						a.push(getBoxed(tags, iregs, fregs, regs, base + i));
					}
					setDyn(tags, regs, dst, a);

				case OP_NEW_OBJECT:
					setDyn(tags, regs, (ins >>> 8) & 0xFF, {});

				case OP_SET_OBJ_FIELD:
					var obj = dget(regs, (ins >>> 8) & 0xFF);
					var val = getBoxed(tags, iregs, fregs, regs, (ins >>> 16) & 0xFF);
					var fname = nget(names, cget(code, pc++));
					UnsafeReflect.setField(obj, fname, val);

				case OP_NEW_MAP:
					var dst = (ins >>> 8) & 0xFF;
					var base = (ins >>> 16) & 0xFF;
					var count = (ins >>> 24) & 0xFF;
					var keyHint = cget(code, pc++);
					setDyn(tags, regs, dst, buildMapFromFrame(tags, iregs, fregs, regs, base, count, keyHint));

				case OP_THROW:
					interp._vmPc = pc - 1;
					throw getBoxed(tags, iregs, fregs, regs, (ins >>> 8) & 0xFF);

				case OP_CAST:
					var a = (ins >>> 8) & 0xFF;
					var b = (ins >>> 16) & 0xFF;
					if (tget(tags, b) == 0) {
						setDyn(tags, regs, a, unwrapCustomClass(dget(regs, b)));
					} else {
						copySlot(tags, iregs, fregs, regs, a, tags, iregs, fregs, regs, b);
					}

				case OP_SET_BYPASS:
					interp.isBypassAccessor = ((ins >>> 8) & 0xFF) != 0;

				case OP_MATCH_ENUM:
					var valReg = (ins >>> 8) & 0xFF;
					var paramBase = (ins >>> 16) & 0xFF;
					var paramCount = (ins >>> 24) & 0xFF;
					var ctorName = nget(names, cget(code, pc++));
					var val = getBoxed(tags, iregs, fregs, regs, valReg);
					var matched = false;
					if (val != null) {
						var isScripted = val is HEnumValue;
						var valStr:String = '';
						var valEnum:HEnumValue = null;
						if (isScripted) {
							valEnum = cast val;
							valStr = valEnum.fieldName;
						} else if (Reflect.isEnumValue(val)) {
							valStr = Std.string(val);
							var parenIdx = valStr.indexOf("(");
							if (parenIdx >= 0) valStr = valStr.substring(0, parenIdx);
						}
						if (valStr == ctorName) {
							var valParams = isScripted ? valEnum.getConstructorArgs() : Type.enumParameters(val);
							for (i in 0...paramCount) {
								setAuto(tags, iregs, fregs, regs, paramBase + i, i < valParams.length ? valParams[i] : null);
							}
							matched = true;
						}
					}
					if (matched) {
						pc++;
					}

				case OP_EXEC_AST:
					interp._vmPc = pc - 1;
					var dst = (ins >>> 8) & 0xFF;
					var astExpr = proto.exprs[(ins >>> 16) & 0xFFFF];
					var res = interp.expr(astExpr);
					interp._vmProto = proto;
					if (ic.version != interp._vmCacheVersion) {
						ic.reset(interp._vmCacheVersion);
					}
					setAuto(tags, iregs, fregs, regs, dst, res);

				default:
					vmError(interp, proto, pc - 1, ECustom('Invalid VM opcode: $op'));
			}
		}
		interp._vmRetTag = 0;
		interp._vmRetDyn = null;
	}
}
