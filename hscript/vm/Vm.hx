package hscript.vm;

import haxe.Constraints.IMap;
import haxe.ds.Vector;
import hscript.cache.AccessBehaviourCache;
import hscript.cache.AccessBehaviourCache.BehaviourKind;
import hscript.Expr;
import hscript.HEnum.HEnumValue;
import hscript.utils.UnsafeReflect;
import hscript.vm.OpCode;
import hscript.vm.Proto;

/**
 * High-speed register-based bytecode VM for hscript-improved.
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
			return exec(interp, proto, null, null, 0, 0);
		} catch (e:Error) {
			if (interp.errorHandler != null) {
				interp.errorHandler(e);
			} else {
				throw e;
			}
			return null;
		} catch (e:Dynamic) {
			var errStr = interp.printCallStack ? Std.string(e) + "\n" + haxe.CallStack.toString(haxe.CallStack.exceptionStack(true)) : Std.string(e);
			if (interp.errorHandler != null) {
				#if hscriptPos
				var line = interp._vmProto != null ? interp._vmProto.getLine(interp._vmPc) : 0;
				var origin = interp._vmProto != null ? interp._vmProto.origin : "hscript";
				interp.errorHandler(new Error(ECustom(errStr), 0, 0, origin, line));
				#else
				interp.errorHandler(Error.ECustom(errStr));
				#end
			} else {
				throw e;
			}
			return null;
		}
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
		if (argc < proto.minParams) {
			var str = "Invalid number of parameters. Got " + argc + ", required " + proto.minParams;
			if (proto.name != null)
				str += " for function '" + proto.name + "'";
			vmError(interp, proto, 0, ECustom(str));
		}
		return exec(interp, proto, closure.upvalues, args, 0, argc);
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

	static inline function allocFrame(interp:Interp, size:Int):Array<Dynamic> {
		var pool = interp._vmFramePool;
		if (pool.length > 0) {
			var f = pool.pop();
			if (f.length < size) {
				#if cpp
				cpp.NativeArray.setSize(f, size);
				#else
				f.resize(size);
				#end
			}
			return f;
		}
		var f = new Array<Dynamic>();
		#if cpp
		cpp.NativeArray.setSize(f, size);
		#else
		f.resize(size);
		#end
		return f;
	}

	static inline function releaseFrame(interp:Interp, f:Array<Dynamic>, size:Int):Void {
		// Clear references so GC can collect objects held in registers
		for (i in 0...size) {
			#if cpp
			cpp.NativeArray.unsafeSet(f, i, null);
			#else
			f[i] = null;
			#end
		}
		var pool = interp._vmFramePool;
		if (pool.length < 32) {
			pool.push(f);
		}
	}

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

	static inline function nget(names:Vector<String>, idx:Int):String {
		#if cpp
		return cpp.NativeArray.unsafeGet(names.toData(), idx);
		#else
		return names[idx];
		#end
	}

	static inline function rget(regs:Array<Dynamic>, idx:Int):Dynamic {
		#if cpp
		return cpp.NativeArray.unsafeGet(regs, idx);
		#else
		return regs[idx];
		#end
	}

	static inline function rset(regs:Array<Dynamic>, idx:Int, v:Dynamic):Void {
		#if cpp
		cpp.NativeArray.unsafeSet(regs, idx, v);
		#else
		regs[idx] = v;
		#end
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

	static function buildArgs(regs:Array<Dynamic>, start:Int, argc:Int):Array<Dynamic> {
		if (argc == 0) return EMPTY_ARGS;
		var args = new Array<Dynamic>();
		#if cpp
		untyped __cpp__('{0}->reserve({1})', args, argc);
		#end
		for (i in 0...argc) {
			args.push(unwrapCustomClass(rget(regs, start + i)));
		}
		return args;
	}

	static function buildMapFromRegs(regs:Array<Dynamic>, base:Int, count:Int):Dynamic {
		var isAllString = true;
		var isAllInt = true;
		var isAllObject = true;
		var isAllEnum = true;
		for (i in 0...count) {
			var k:Dynamic = rget(regs, base + i * 2);
			if (isAllString && !(k is String)) isAllString = false;
			if (isAllInt && !(k is Int)) isAllInt = false;
			if (isAllObject && !Reflect.isObject(k)) isAllObject = false;
			if (isAllEnum && !Reflect.isEnumValue(k)) isAllEnum = false;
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
			map.set(rget(regs, base + i * 2), rget(regs, base + i * 2 + 1));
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

	#if !debug
	@:noDebug
	#end
	public static function exec(
		interp:Interp,
		proto:Proto,
		upvalues:Null<Vector<UpvalueCell>>,
		argSource:Null<Array<Dynamic>>,
		argStart:Int,
		argc:Int
	):Dynamic {
		final code = proto.code;
		final consts = proto.consts;
		final names = proto.names;
		final tryTable = proto.tryTable;
		final hasTry = tryTable.length > 0;
		final frameSize = proto.maxRegs;
		final regs = allocFrame(interp, frameSize);

		// Bind parameters into registers 0..paramCount-1
		final pCount = proto.paramCount;
		if (pCount > 0) {
			final pCell = proto.paramIsCell;
			if (argc == pCount || !proto.hasOpt) {
				final copyLen = argc < pCount ? argc : pCount;
				for (i in 0...copyLen) {
					var val = rget(argSource, argStart + i);
					rset(regs, i, pCell[i] ? ({val: val} : UpvalueCell) : val);
				}
				for (i in copyLen...pCount) {
					rset(regs, i, pCell[i] ? ({val: null} : UpvalueCell) : null);
				}
			} else {
				// Optional parameter alignment (matches Interp.hx EFunction logic)
				final pOpt = proto.paramOpt;
				var extraParams = argc - proto.minParams;
				var pos = 0;
				for (i in 0...pCount) {
					var val:Dynamic;
					if (pOpt[i]) {
						if (extraParams > 0) {
							val = rget(argSource, argStart + pos);
							pos++;
							extraParams--;
						} else {
							val = null;
						}
					} else {
						val = pos < argc ? rget(argSource, argStart + pos) : null;
						pos++;
					}
					rset(regs, i, pCell[i] ? ({val: val} : UpvalueCell) : val);
				}
			}
		}

		final prevProto = interp._vmProto;
		final prevPc = interp._vmPc;
		interp._vmProto = proto;

		var pc = 0;
		final codeLen = code.length;

		// Outer loop only re-enters on caught exceptions when hasTry is true
		while (true) {
			try {
				while (pc < codeLen) {
					final ins = cget(code, pc++);
					final op:OpCode = cast (ins & 0xFF);
					switch (op) {
						case OP_NOP:

						case OP_MOVE:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF));

						case OP_LOAD_NULL:
							rset(regs, (ins >>> 8) & 0xFF, null);

						case OP_LOAD_TRUE:
							rset(regs, (ins >>> 8) & 0xFF, true);

						case OP_LOAD_FALSE:
							rset(regs, (ins >>> 8) & 0xFF, false);

						case OP_LOAD_INT:
							rset(regs, (ins >>> 8) & 0xFF, ((ins >>> 16) & 0xFFFF) - 32768);

						case OP_LOAD_K:
							rset(regs, (ins >>> 8) & 0xFF, kget(consts, (ins >>> 16) & 0xFFFF));

						case OP_NEW_CELL:
							var b = (ins >>> 16) & 0xFF;
							var initVal:Dynamic = b == 255 ? null : rget(regs, b);
							rset(regs, (ins >>> 8) & 0xFF, ({val: initVal} : UpvalueCell));

						case OP_GET_CELL:
							var cell:UpvalueCell = cast rget(regs, (ins >>> 16) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, cell.val);

						case OP_SET_CELL:
							var cell:UpvalueCell = cast rget(regs, (ins >>> 8) & 0xFF);
							cell.val = rget(regs, (ins >>> 16) & 0xFF);

						case OP_GET_UPVAL:
							rset(regs, (ins >>> 8) & 0xFF, upvalues[(ins >>> 16) & 0xFF].val);

						case OP_SET_UPVAL:
							upvalues[(ins >>> 8) & 0xFF].val = rget(regs, (ins >>> 16) & 0xFF);

						case OP_GET_GLOBAL:
							interp._vmPc = pc - 1;
							var id = names[(ins >>> 16) & 0xFFFF];
							rset(regs, (ins >>> 8) & 0xFF, interp.resolveGlobal(id, true));

						case OP_GET_GLOBAL_OPT:
							var id = names[(ins >>> 16) & 0xFFFF];
							rset(regs, (ins >>> 8) & 0xFF, interp.resolveGlobal(id, false));

						case OP_SET_GLOBAL:
							interp._vmPc = pc - 1;
							var a = (ins >>> 8) & 0xFF;
							var id = names[(ins >>> 16) & 0xFFFF];
							var res = interp.assignGlobal(id, rget(regs, a));
							rset(regs, a, res);

						case OP_DEF_GLOBAL:
							var a = (ins >>> 8) & 0xFF;
							var id = names[(ins >>> 16) & 0xFFFF];
							var flags = code[pc++];
							var val = rget(regs, a);
							interp.variableCache.removeCache(id);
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
							var obj = rget(regs, b);
							if (obj == null) {
								if (safe) {
									rset(regs, a, null);
								} else {
									interp._vmPc = pc - 2;
									vmError(interp, proto, pc - 2, EInvalidAccess(fieldName));
								}
							} else if (!interp.useRedirects && !interp.isBypassAccessor && AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
								rset(regs, a, UnsafeReflect.getProperty(obj, fieldName));
							} else {
								interp._vmPc = pc - 2;
								rset(regs, a, interp.get(obj, fieldName));
							}

						case OP_GET_FIELD_PATH:
							var a = (ins >>> 8) & 0xFF;
							var b = (ins >>> 16) & 0xFF;
							var flag = (ins >>> 24) & 0xFF; // 0=normal, 1=safe, 2=soft prefix
							var fieldName = nget(names, cget(code, pc++));
							var fullPath = nget(names, cget(code, pc++));
							var obj = rget(regs, b);
							if (obj == null) {
								var cl = interp.variableCache.resolveFieldPathCache(fullPath);
								if (cl != null) {
									rset(regs, a, cl);
								} else if (flag != 0) {
									rset(regs, a, null);
								} else {
									interp._vmPc = pc - 3;
									vmError(interp, proto, pc - 3, EUnknownVariable(fullPath));
								}
							} else if (!interp.useRedirects && !interp.isBypassAccessor && AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
								rset(regs, a, UnsafeReflect.getProperty(obj, fieldName));
							} else {
								interp._vmPc = pc - 3;
								rset(regs, a, interp.get(obj, fieldName));
							}

						case OP_SET_FIELD_K:
							var objReg = (ins >>> 8) & 0xFF;
							var valReg = (ins >>> 16) & 0xFF;
							var safe = ((ins >>> 24) & 0xFF) != 0;
							var fieldName = nget(names, cget(code, pc++));
							var obj = rget(regs, objReg);
							if (obj == null) {
								if (safe) {
									rset(regs, valReg, null);
								} else {
									interp._vmPc = pc - 2;
									vmError(interp, proto, pc - 2, EInvalidAccess(fieldName));
								}
							} else if (!interp.useRedirects && !interp.isBypassAccessor && AccessBehaviourCache.behaviourKindOf(obj) == NORMAL) {
								var val = rget(regs, valReg);
								#if cpp
								untyped __cpp__('{0}->__SetField({1}, {2}, ::hx::paccAlways)', obj, fieldName, val);
								#else
								UnsafeReflect.setProperty(obj, fieldName, val);
								#end
							} else {
								interp._vmPc = pc - 2;
								rset(regs, valReg, interp.set(obj, fieldName, rget(regs, valReg)));
							}

						case OP_GET_INDEX:
							var arr:Dynamic = rget(regs, (ins >>> 16) & 0xFF);
							var idx:Dynamic = rget(regs, (ins >>> 24) & 0xFF);
							if (arr is IMap) {
								rset(regs, (ins >>> 8) & 0xFF, (cast arr : IMap<Dynamic, Dynamic>).get(idx));
							} else {
								rset(regs, (ins >>> 8) & 0xFF, arr[idx]);
							}

						case OP_SET_INDEX:
							var arr:Dynamic = rget(regs, (ins >>> 8) & 0xFF);
							var idx:Dynamic = rget(regs, (ins >>> 16) & 0xFF);
							var val:Dynamic = rget(regs, (ins >>> 24) & 0xFF);
							if (arr is IMap) {
								(cast arr : IMap<Dynamic, Dynamic>).set(idx, val);
							} else {
								arr[idx] = val;
							}

						case OP_ADD:
							var v1:Dynamic = rget(regs, (ins >>> 16) & 0xFF);
							var v2:Dynamic = rget(regs, (ins >>> 24) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, v1 + v2);

						case OP_SUB:
							var f1:Float = rget(regs, (ins >>> 16) & 0xFF);
							var f2:Float = rget(regs, (ins >>> 24) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, f1 - f2);

						case OP_MUL:
							var f1:Float = rget(regs, (ins >>> 16) & 0xFF);
							var f2:Float = rget(regs, (ins >>> 24) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, f1 * f2);

						case OP_DIV:
							var f1:Float = rget(regs, (ins >>> 16) & 0xFF);
							var f2:Float = rget(regs, (ins >>> 24) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, f1 / f2);

						case OP_MOD:
							var f1:Float = rget(regs, (ins >>> 16) & 0xFF);
							var f2:Float = rget(regs, (ins >>> 24) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, f1 % f2);

						case OP_BAND:
							rset(regs, (ins >>> 8) & 0xFF, (rget(regs, (ins >>> 16) & 0xFF) : Int) & (rget(regs, (ins >>> 24) & 0xFF) : Int));

						case OP_BOR:
							rset(regs, (ins >>> 8) & 0xFF, (rget(regs, (ins >>> 16) & 0xFF) : Int) | (rget(regs, (ins >>> 24) & 0xFF) : Int));

						case OP_BXOR:
							rset(regs, (ins >>> 8) & 0xFF, (rget(regs, (ins >>> 16) & 0xFF) : Int) ^ (rget(regs, (ins >>> 24) & 0xFF) : Int));

						case OP_SHL:
							rset(regs, (ins >>> 8) & 0xFF, (rget(regs, (ins >>> 16) & 0xFF) : Int) << (rget(regs, (ins >>> 24) & 0xFF) : Int));

						case OP_SHR:
							rset(regs, (ins >>> 8) & 0xFF, (rget(regs, (ins >>> 16) & 0xFF) : Int) >> (rget(regs, (ins >>> 24) & 0xFF) : Int));

						case OP_USHR:
							rset(regs, (ins >>> 8) & 0xFF, (rget(regs, (ins >>> 16) & 0xFF) : Int) >>> (rget(regs, (ins >>> 24) & 0xFF) : Int));

						case OP_EQ:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) == rget(regs, (ins >>> 24) & 0xFF));

						case OP_NEQ:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) != rget(regs, (ins >>> 24) & 0xFF));

						case OP_LT:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) < rget(regs, (ins >>> 24) & 0xFF));

						case OP_LTE:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) <= rget(regs, (ins >>> 24) & 0xFF));

						case OP_GT:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) > rget(regs, (ins >>> 24) & 0xFF));

						case OP_GTE:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) >= rget(regs, (ins >>> 24) & 0xFF));

						case OP_ADD_INT_K:
							var a = (ins >>> 8) & 0xFF;
							rset(regs, a, rget(regs, a) + (((ins >>> 16) & 0xFFFF) - 32768));

						case OP_IS_TYPE:
							rset(regs, (ins >>> 8) & 0xFF, checkIsTypeVal(rget(regs, (ins >>> 16) & 0xFF), rget(regs, (ins >>> 24) & 0xFF)));

						case OP_IS_PRIM:
							var v:Dynamic = rget(regs, (ins >>> 16) & 0xFF);
							var res:Bool = switch ((ins >>> 24) & 0xFF) {
								case 0: Std.isOfType(v, Int);
								case 1: Std.isOfType(v, Float);
								case 2: Std.isOfType(v, Bool);
								case 3: Std.isOfType(v, String);
								case 4: Std.isOfType(v, Dynamic);
								case 5: Std.isOfType(v, Class);
								case 6: Std.isOfType(v, IMap);
								default: false;
							};
							rset(regs, (ins >>> 8) & 0xFF, res);

						case OP_NEW_INT_ITER:
							rset(regs, (ins >>> 8) & 0xFF, new IntIterator(rget(regs, (ins >>> 16) & 0xFF), rget(regs, (ins >>> 24) & 0xFF)));

						case OP_NOT:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) != true);

						case OP_NEG:
							var f1:Float = rget(regs, (ins >>> 16) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, -f1);

						case OP_BNOT:
							rset(regs, (ins >>> 8) & 0xFF, ~(rget(regs, (ins >>> 16) & 0xFF) : Int));

						case OP_TO_BOOL:
							rset(regs, (ins >>> 8) & 0xFF, rget(regs, (ins >>> 16) & 0xFF) == true);

						case OP_JMP:
							pc += ((ins >>> 16) & 0xFFFF) - 32768;

						case OP_JMP_FALSE:
							if (rget(regs, (ins >>> 8) & 0xFF) != true)
								pc += ((ins >>> 16) & 0xFFFF) - 32768;

						case OP_JMP_TRUE:
							if (rget(regs, (ins >>> 8) & 0xFF) == true)
								pc += ((ins >>> 16) & 0xFFFF) - 32768;

						case OP_JMP_NULL:
							if (rget(regs, (ins >>> 8) & 0xFF) == null)
								pc += ((ins >>> 16) & 0xFFFF) - 32768;

						case OP_JMP_NOT_NULL:
							if (rget(regs, (ins >>> 8) & 0xFF) != null)
								pc += ((ins >>> 16) & 0xFFFF) - 32768;

						case OP_FOR_INT_PREP:
							var a = (ins >>> 8) & 0xFF;
							var startVal:Int = rget(regs, a);
							var endVal:Int = rget(regs, a + 1);
							rset(regs, a, startVal);
							rset(regs, a + 1, endVal);
							if (startVal >= endVal) {
								pc += ((ins >>> 16) & 0xFFFF) - 32768;
							}

						case OP_FOR_INT_STEP:
							var a = (ins >>> 8) & 0xFF;
							var nextVal:Int = (rget(regs, a) : Int) + 1;
							var endVal:Int = rget(regs, a + 1);
							rset(regs, a, nextVal);
							if (nextVal < endVal) {
								pc += ((ins >>> 16) & 0xFFFF) - 32768;
							}

						case OP_ITER_INIT:
							var a = (ins >>> 8) & 0xFF;
							var isKv = ((ins >>> 16) & 0xFF) != 0;
							var obj = rget(regs, a);
							if (obj is Array) {
								// Fast array path: no iterator allocation!
								rset(regs, a + 1, 0);
							} else {
								interp._vmPc = pc - 1;
								var it = interp.makeIterator(obj, isKv);
								rset(regs, a, it);
								rset(regs, a + 1, -1);
							}

						case OP_ITER_NEXT:
							var a = (ins >>> 8) & 0xFF;
							var idx:Int = rget(regs, a + 1);
							if (idx >= 0) {
								var arr:Array<Dynamic> = cast rget(regs, a);
								if (idx < arr.length) {
									rset(regs, a + 2, arr[idx]);
									rset(regs, a + 1, idx + 1);
								} else {
									pc += ((ins >>> 16) & 0xFFFF) - 32768;
								}
							} else {
								var it:Iterator<Dynamic> = cast rget(regs, a);
								if (it.hasNext()) {
									rset(regs, a + 2, it.next());
								} else {
									pc += ((ins >>> 16) & 0xFFFF) - 32768;
								}
							}

						case OP_ITER_NEXT_KV:
							var a = (ins >>> 8) & 0xFF;
							var idx:Int = rget(regs, a + 1);
							if (idx >= 0) {
								var arr:Array<Dynamic> = cast rget(regs, a);
								if (idx < arr.length) {
									rset(regs, a + 2, idx);
									rset(regs, a + 3, arr[idx]);
									rset(regs, a + 1, idx + 1);
								} else {
									pc += ((ins >>> 16) & 0xFFFF) - 32768;
								}
							} else {
								var it:Iterator<Dynamic> = cast rget(regs, a);
								if (it.hasNext()) {
									var pair:Dynamic = it.next();
									rset(regs, a + 2, pair.key);
									rset(regs, a + 3, pair.value);
								} else {
									pc += ((ins >>> 16) & 0xFFFF) - 32768;
								}
							}

						case OP_CALL:
							interp._vmPc = pc - 1;
							var dst = (ins >>> 8) & 0xFF;
							var base = (ins >>> 16) & 0xFF;
							var callArgc = (ins >>> 24) & 0xFF;
							var fn = rget(regs, base);
							var vc = fn != null ? interp._vmClosures.get(fn) : null;
							if (vc != null) {
								// Zero-allocation direct VM-to-VM call!
								var cProto = vc.proto;
								if (callArgc < cProto.minParams) {
									var str = "Invalid number of parameters. Got " + callArgc + ", required " + cProto.minParams;
									if (cProto.name != null) str += " for function '" + cProto.name + "'";
									vmError(interp, proto, pc - 1, ECustom(str));
								}
								var res = exec(vc.interp, cProto, vc.upvalues, regs, base + 1, callArgc);
								interp._vmProto = proto;
								rset(regs, dst, res);
							} else {
								var args = buildArgs(regs, base + 1, callArgc);
								var res = interp.call(null, fn, args);
								interp._vmProto = proto;
								rset(regs, dst, res);
							}

						case OP_CALL_METHOD:
							interp._vmPc = pc - 1;
							var dst = (ins >>> 8) & 0xFF;
							var base = (ins >>> 16) & 0xFF;
							var callArgc = (ins >>> 24) & 0xFF;
							var raw = code[pc++];
							var safe = (raw & (1 << 30)) != 0;
							var methodName = names[raw & 0x3FFFFFFF];
							var obj = rget(regs, base);
							if (obj == null) {
								if (safe) {
									rset(regs, dst, null);
								} else {
									vmError(interp, proto, pc - 2, EInvalidAccess(methodName));
								}
							} else {
								var args = buildArgs(regs, base + 1, callArgc);
								var res = interp.fcall(obj, methodName, args);
								interp._vmProto = proto;
								rset(regs, dst, res);
							}

						case OP_NEW:
							interp._vmPc = pc - 1;
							var dst = (ins >>> 8) & 0xFF;
							var base = (ins >>> 16) & 0xFF;
							var callArgc = (ins >>> 24) & 0xFF;
							var className = names[code[pc++]];
							var args = buildArgs(regs, base, callArgc);
							var res = interp.cnew(className, args);
							interp._vmProto = proto;
							rset(regs, dst, res);

						case OP_CLOSURE:
							var dst = (ins >>> 8) & 0xFF;
							var childProto = proto.protos[(ins >>> 16) & 0xFFFF];
							var uvDescs = childProto.upvalues;
							var childUpvals:Vector<UpvalueCell> = null;
							if (uvDescs.length > 0) {
								childUpvals = new Vector<UpvalueCell>(uvDescs.length);
								for (i in 0...uvDescs.length) {
									var d = uvDescs[i];
									childUpvals[i] = d.isLocal ? cast rget(regs, d.index) : upvalues[d.index];
								}
							}
							var vc = new VmClosure(childProto, childUpvals, interp);
							rset(regs, dst, wrapClosure(vc));

						case OP_RETURN:
							var retVal = rget(regs, (ins >>> 8) & 0xFF);
							interp._vmProto = prevProto;
							interp._vmPc = prevPc;
							releaseFrame(interp, regs, frameSize);
							return retVal;

						case OP_RETURN_NULL:
							interp._vmProto = prevProto;
							interp._vmPc = prevPc;
							releaseFrame(interp, regs, frameSize);
							return null;

						case OP_NEW_ARRAY:
							var dst = (ins >>> 8) & 0xFF;
							var base = (ins >>> 16) & 0xFF;
							var count = (ins >>> 24) & 0xFF;
							var a = new Array<Dynamic>();
							#if cpp
							if (count > 0) untyped __cpp__('{0}->reserve({1})', a, count);
							#end
							for (i in 0...count) {
								a.push(rget(regs, base + i));
							}
							rset(regs, dst, a);

						case OP_NEW_OBJECT:
							rset(regs, (ins >>> 8) & 0xFF, {});

						case OP_SET_OBJ_FIELD:
							var obj = rget(regs, (ins >>> 8) & 0xFF);
							var val = rget(regs, (ins >>> 16) & 0xFF);
							var fname = names[code[pc++]];
							UnsafeReflect.setField(obj, fname, val);

						case OP_NEW_MAP:
							var dst = (ins >>> 8) & 0xFF;
							var base = (ins >>> 16) & 0xFF;
							var count = (ins >>> 24) & 0xFF;
							rset(regs, dst, buildMapFromRegs(regs, base, count));

						case OP_THROW:
							interp._vmPc = pc - 1;
							throw rget(regs, (ins >>> 8) & 0xFF);

						case OP_CAST:
							var v = rget(regs, (ins >>> 16) & 0xFF);
							rset(regs, (ins >>> 8) & 0xFF, unwrapCustomClass(v));

						case OP_SET_BYPASS:
							interp.isBypassAccessor = ((ins >>> 8) & 0xFF) != 0;

						case OP_MATCH_ENUM:
							var valReg = (ins >>> 8) & 0xFF;
							var paramBase = (ins >>> 16) & 0xFF;
							var paramCount = (ins >>> 24) & 0xFF;
							var ctorName = names[code[pc++]];
							var val = rget(regs, valReg);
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
										rset(regs, paramBase + i, i < valParams.length ? valParams[i] : null);
									}
									matched = true;
								}
							}
							if (matched) {
								pc++; // skip the fail-jump word immediately following OP_MATCH_ENUM
							}

						case OP_EXEC_AST:
							interp._vmPc = pc - 1;
							var dst = (ins >>> 8) & 0xFF;
							var astExpr = proto.exprs[(ins >>> 16) & 0xFFFF];
							var res = interp.expr(astExpr);
							interp._vmProto = proto;
							rset(regs, dst, res);

						default:
							vmError(interp, proto, pc - 1, ECustom('Invalid VM opcode: $op'));
					}
				}
				interp._vmProto = prevProto;
				interp._vmPc = prevPc;
				releaseFrame(interp, regs, frameSize);
				return null;
			} catch (err:Dynamic) {
				if (hasTry) {
					var failPc = pc - 1;
					var caught = false;
					// Search innermost handler first (tryTable entries are added innermost-first)
					for (i in 0...tryTable.length) {
						var h = tryTable[i];
						if (failPc >= h.startPc && failPc < h.endPc) {
							if (h.isBypassCleanup) {
								interp.isBypassAccessor = h.savedBypass;
							} else {
								rset(regs, h.errReg, err);
								pc = h.catchPc;
								caught = true;
								break;
							}
						}
					}
					if (caught) continue;
				}
				interp._vmProto = prevProto;
				interp._vmPc = prevPc;
				releaseFrame(interp, regs, frameSize);
				#if hl
				hl.Api.rethrow(err);
				#else
				throw err;
				#end
			}
		}
	}
}
