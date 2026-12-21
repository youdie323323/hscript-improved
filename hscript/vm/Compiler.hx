package hscript.vm;

import haxe.ds.Vector;
import hscript.Expr;
import hscript.vm.OpCode;
import hscript.vm.Proto;

private typedef LocalVar = {
	var name:String;
	var reg:Int;
	var scopeDepth:Int;
	var isCell:Bool;
}

private typedef ScopeSave = {
	var savedLocals:Int;
	var savedRegTop:Int;
}

private typedef LoopCtx = {
	var breakPatches:Array<Int>;
	var continuePatches:Array<Int>;
	var continueTarget:Int; // -1 if patched at end (e.g. for/do-while)
	var bypassDepth:Int;
}

private class CompileFallback {
	public function new() {}
}

/**
 * Compiles an HScript Expr AST into an immutable register-based bytecode Proto.
 */
class Compiler {
	static inline var MAX_REG = 248;

	var parent:Null<Compiler>;
	var fnDepth:Int;
	var scopeDepth:Int = 0;
	var bypassDepth:Int = 0;

	var code:Array<Int> = [];
	var consts:Array<Dynamic> = [];
	var constTags:Array<Int> = [];
	var constInts:Array<Int> = [];
	var constFloats:Array<Float> = [];
	var constIntMap:Map<Int, Int> = new Map();
	var constStrMap:Map<String, Int> = new Map();
	var names:Array<String> = [];
	var nameMap:Map<String, Int> = new Map();
	var protos:Array<Proto> = [];
	var exprs:Array<Expr> = [];
	var upvalues:Array<UpvalueDesc> = [];
	var tryTable:Array<TryHandler> = [];
	var methodIcCount:Int = 0;

	var locals:Array<LocalVar> = [];
	var topLevelVars:Map<String, Bool> = new Map();
	var capturedNames:Map<String, Bool>;
	var loops:Array<LoopCtx> = [];

	var regTop:Int = 0;
	var maxRegs:Int = 1;

	var origin:String = "hscript";
	var lineStarts:Array<Int> = [];
	var lineNums:Array<Int> = [];
	var lastLine:Int = -1;

	function new(parent:Null<Compiler>, fnDepth:Int, capturedNames:Map<String, Bool>) {
		this.parent = parent;
		this.fnDepth = fnDepth;
		this.capturedNames = capturedNames;
	}

	/** Compile a top-level script expression into a reusable Proto. */
	public static function compile(expr:Expr):Proto {
		if (expr == null) {
			var p = new Proto();
			p.code = Vector.fromArrayCopy([OpCode.abc(OP_RETURN_NULL, 0, 0, 0)]);
			p.consts = new Vector(0);
			p.constTags = new Vector(0);
			p.constInts = new Vector(0);
			p.constFloats = new Vector(0);
			p.names = new Vector(0);
			p.protos = new Vector(0);
			p.exprs = new Vector(0);
			p.upvalues = new Vector(0);
			p.tryTable = new Vector(0);
			p.maxRegs = 1;
			return p;
		}
		try {
			var captured = new Map<String, Bool>();
			collectCaptured(expr, false, captured);
			var c = new Compiler(null, 0, captured);
			#if hscriptPos
			if (expr.origin != null) c.origin = expr.origin;
			#end
			var resReg = c.allocReg();
			c.compileTopExpr(expr, resReg);
			c.emit(OpCode.abc(OP_RETURN, resReg, 0, 0));
			return c.finish(null, [], null);
		} catch (_:CompileFallback) {
			var p = new Proto();
			p.fallbackExpr = expr;
			#if hscriptPos
			if (expr.origin != null) p.origin = expr.origin;
			#end
			return p;
		}
	}

	/** Compile a single function (used by CustomClassHandler and nested EFunction). */
	public static function compileFunction(params:Array<Argument>, body:Expr, name:Null<String>):Proto {
		try {
			var captured = new Map<String, Bool>();
			collectCaptured(body, false, captured);
			var c = new Compiler(null, 1, captured);
			#if hscriptPos
			if (body != null && body.origin != null) c.origin = body.origin;
			#end
			return c.compileFunctionBody(params, body, name);
		} catch (_:CompileFallback) {
			var p = new Proto();
			p.fallbackExpr = body;
			p.name = name;
			return p;
		}
	}

	/**
	 * Conservative pre-pass: records any identifier referenced inside a nested EFunction.
	 * Any local variable whose name appears in this map is allocated as a mutable UpvalueCell.
	 */
	static function collectCaptured(e:Expr, inInnerFn:Bool, out:Map<String, Bool>):Void {
		if (e == null) return;
		switch (Tools.expr(e)) {
			case EIdent(id):
				if (inInnerFn) out.set(id, true);
			case EVar(_, _, ev, _, _, _, _, _, _, _, _):
				if (ev != null) collectCaptured(ev, inInnerFn, out);
			case EParent(x) | EUnop(_, _, x) | EThrow(x) | EMeta(_, _, x) | ECheckType(x, _) | ECast(x, _):
				collectCaptured(x, inInnerFn, out);
			case EReturn(x):
				if (x != null) collectCaptured(x, inInnerFn, out);
			case EBlock(el) | EArrayDecl(el, _):
				for (x in el) collectCaptured(x, inInnerFn, out);
			case EField(x, _, _):
				collectCaptured(x, inInnerFn, out);
			case EBinop(_, e1, e2):
				collectCaptured(e1, inInnerFn, out);
				collectCaptured(e2, inInnerFn, out);
			case ECall(x, params):
				collectCaptured(x, inInnerFn, out);
				for (p in params) collectCaptured(p, inInnerFn, out);
			case EIf(cond, e1, e2):
				collectCaptured(cond, inInnerFn, out);
				collectCaptured(e1, inInnerFn, out);
				if (e2 != null) collectCaptured(e2, inInnerFn, out);
			case EWhile(cond, x) | EDoWhile(cond, x):
				collectCaptured(cond, inInnerFn, out);
				collectCaptured(x, inInnerFn, out);
			case EFor(_, it, x, _):
				collectCaptured(it, inInnerFn, out);
				collectCaptured(x, inInnerFn, out);
			case EFunction(_, fexpr, _, _, _, _, _, _, _, _):
				collectCaptured(fexpr, true, out);
			case EArray(x, idx):
				collectCaptured(x, inInnerFn, out);
				collectCaptured(idx, inInnerFn, out);
			case ENew(_, params, _):
				for (p in params) collectCaptured(p, inInnerFn, out);
			case ETry(x, _, _, ec):
				collectCaptured(x, inInnerFn, out);
				collectCaptured(ec, inInnerFn, out);
			case EObject(fl):
				for (f in fl) collectCaptured(f.e, inInnerFn, out);
			case ETernary(cond, e1, e2):
				collectCaptured(cond, inInnerFn, out);
				collectCaptured(e1, inInnerFn, out);
				collectCaptured(e2, inInnerFn, out);
			case ESwitch(x, cases, def):
				collectCaptured(x, inInnerFn, out);
				for (c in cases) {
					for (v in c.values) collectCaptured(v, inInnerFn, out);
					if (c.hasGuard && c.guard != null) collectCaptured(c.guard, inInnerFn, out);
					collectCaptured(c.expr, inInnerFn, out);
				}
				if (def != null) collectCaptured(def, inInnerFn, out);
			default:
		}
	}

	inline function allocReg():Int {
		var r = regTop++;
		if (r >= MAX_REG) throw new CompileFallback();
		if (regTop > maxRegs) maxRegs = regTop;
		return r;
	}

	inline function allocRegs(n:Int):Int {
		var base = regTop;
		regTop += n;
		if (regTop > MAX_REG) throw new CompileFallback();
		if (regTop > maxRegs) maxRegs = regTop;
		return base;
	}

	inline function freeTo(saved:Int):Void {
		regTop = saved;
	}

	inline function recordLine(e:Expr):Void {
		#if hscriptPos
		if (e != null && e.line != lastLine) {
			lastLine = e.line;
			var pc = code.length;
			if (lineStarts.length > 0 && lineStarts[lineStarts.length - 1] == pc) {
				lineNums[lineNums.length - 1] = e.line;
			} else {
				lineStarts.push(pc);
				lineNums.push(e.line);
			}
		}
		#end
	}

	inline function emit(ins:Int):Int {
		var pc = code.length;
		code.push(ins);
		return pc;
	}

	function emitJump(op:OpCode, reg:Int):Int {
		return emit(OpCode.asbx(op, reg, 0));
	}

	function patchJump(jmpPc:Int, targetPc:Int):Void {
		var ins = code[jmpPc];
		if (OpCode.getOp(ins) == OP_JMP_CMP) {
			// 2-word fused jump: offset sits in code[jmpPc + 1], relative to pc after reading offset (jmpPc + 2)
			code[jmpPc + 1] = targetPc - (jmpPc + 2);
			return;
		}
		var offset = targetPc - (jmpPc + 1);
		if (offset < -32768 || offset > 32767) throw new CompileFallback();
		code[jmpPc] = OpCode.asbx(OpCode.getOp(ins), OpCode.getA(ins), offset);
	}

	function addConstInt(iv:Int):Int {
		var existing = constIntMap.get(iv);
		if (existing != null) return existing;
		var idx = consts.length;
		if (idx >= 65535) throw new CompileFallback();
		consts.push(iv);
		constTags.push(RegTag.T_INT);
		constInts.push(iv);
		constFloats.push(iv);
		constIntMap.set(iv, idx);
		return idx;
	}

	function addConstFloat(fv:Float):Int {
		var idx = consts.length;
		if (idx >= 65535) throw new CompileFallback();
		consts.push(fv);
		constTags.push(RegTag.T_FLOAT);
		constInts.push(0);
		constFloats.push(fv);
		return idx;
	}

	function addConst(v:Dynamic):Int {
		if (v is String) {
			var sv:String = v;
			var existing = constStrMap.get(sv);
			if (existing != null) return existing;
			var idx = consts.length;
			if (idx >= 65535) throw new CompileFallback();
			consts.push(sv);
			constTags.push(RegTag.T_DYN);
			constInts.push(0);
			constFloats.push(0.0);
			constStrMap.set(sv, idx);
			return idx;
		}
		if (v is Int) {
			return addConstInt(Std.int(v));
		}
		if (v is Float) {
			return addConstFloat((v : Float));
		}
		var idx = consts.length;
		if (idx >= 65535) throw new CompileFallback();
		consts.push(v);
		constTags.push(RegTag.T_DYN);
		constInts.push(0);
		constFloats.push(0.0);
		return idx;
	}

	function addName(s:String):Int {
		var existing = nameMap.get(s);
		if (existing != null) return existing;
		var idx = names.length;
		if (idx >= 65535) throw new CompileFallback();
		names.push(s);
		nameMap.set(s, idx);
		return idx;
	}

	function addExpr(e:Expr):Int {
		var idx = exprs.length;
		if (idx >= 65535) throw new CompileFallback();
		exprs.push(e);
		return idx;
	}

	function addProto(p:Proto):Int {
		var idx = protos.length;
		if (idx >= 65535) throw new CompileFallback();
		protos.push(p);
		return idx;
	}

	function declareLocal(name:String, forceCell:Bool = false):LocalVar {
		var reg = allocReg();
		var isCell = forceCell || capturedNames.exists(name);
		var lv:LocalVar = {
			name: name,
			reg: reg,
			scopeDepth: scopeDepth,
			isCell: isCell
		};
		locals.push(lv);
		return lv;
	}

	function findLocal(name:String):Null<LocalVar> {
		var i = locals.length - 1;
		while (i >= 0) {
			if (locals[i].name == name) return locals[i];
			i--;
		}
		return null;
	}

	function resolveUpvalue(name:String):Int {
		if (parent == null) return -1;
		var lv = parent.findLocal(name);
		if (lv != null) {
			lv.isCell = true;
			return addUpvalue(true, lv.reg);
		}
		var up = parent.resolveUpvalue(name);
		if (up >= 0) {
			return addUpvalue(false, up);
		}
		return -1;
	}

	function addUpvalue(isLocal:Bool, index:Int):Int {
		for (i in 0...upvalues.length) {
			var u = upvalues[i];
			if (u.isLocal == isLocal && u.index == index) return i;
		}
		var idx = upvalues.length;
		if (idx >= 255) throw new CompileFallback();
		upvalues.push({isLocal: isLocal, index: index});
		return idx;
	}

	function pushScope():ScopeSave {
		scopeDepth++;
		return {savedLocals: locals.length, savedRegTop: regTop};
	}

	function popScope(saved:ScopeSave):Void {
		scopeDepth--;
		while (locals.length > saved.savedLocals) {
			locals.pop();
		}
		regTop = saved.savedRegTop;
	}

	function compileFunctionBody(params:Array<Argument>, body:Expr, name:Null<String>):Proto {
		// Allocate parameter registers 0..params.length-1
		for (p in params) {
			declareLocal(p.name);
		}
		// Apply default parameter values if present (`function foo(x = 1)`)
		for (i in 0...params.length) {
			var p = params[i];
			if (p.value != null) {
				var lv = locals[i];
				var saved = regTop;
				if (lv.isCell) {
					var tmp = allocReg();
					emit(OpCode.abc(OP_GET_CELL, tmp, lv.reg, 0));
					var jmpNotNull = emitJump(OP_JMP_NOT_NULL, tmp);
					compileExpr(p.value, tmp, true);
					emit(OpCode.abc(OP_SET_CELL, lv.reg, tmp, 0));
					patchJump(jmpNotNull, code.length);
				} else {
					var jmpNotNull = emitJump(OP_JMP_NOT_NULL, lv.reg);
					compileExpr(p.value, lv.reg, true);
					patchJump(jmpNotNull, code.length);
				}
				freeTo(saved);
			}
		}
		var resReg = allocReg();
		if (body != null) {
			compileExpr(body, resReg, true);
			emit(OpCode.abc(OP_RETURN, resReg, 0, 0));
		} else {
			emit(OpCode.abc(OP_RETURN_NULL, 0, 0, 0));
		}
		return finish(name, params, null);
	}

	function finish(name:Null<String>, params:Array<Argument>, fallback:Null<Expr>):Proto {
		var p = new Proto();
		p.code = Vector.fromArrayCopy(code);
		p.consts = Vector.fromArrayCopy(consts);
		p.constTags = Vector.fromArrayCopy(constTags);
		p.constInts = Vector.fromArrayCopy(constInts);
		p.constFloats = Vector.fromArrayCopy(constFloats);
		p.names = Vector.fromArrayCopy(names);
		p.protos = Vector.fromArrayCopy(protos);
		p.exprs = Vector.fromArrayCopy(exprs);
		p.upvalues = Vector.fromArrayCopy(upvalues);
		p.tryTable = Vector.fromArrayCopy(tryTable);
		p.maxRegs = maxRegs;
		p.methodIcCount = methodIcCount;
		p.name = name;
		p.origin = origin;
		p.lineStarts = Vector.fromArrayCopy(lineStarts);
		p.lineNums = Vector.fromArrayCopy(lineNums);
		p.fallbackExpr = fallback;

		p.paramCount = params.length;
		var minP = 0;
		var hasO = false;
		var pOpt = new Vector<Bool>(params.length);
		var pCell = new Vector<Bool>(params.length);
		for (i in 0...params.length) {
			if (params[i].opt) {
				hasO = true;
				pOpt[i] = true;
			} else {
				minP++;
				pOpt[i] = false;
			}
			pCell[i] = (i < locals.length && locals[i].isCell);
		}
		p.minParams = minP;
		p.hasOpt = hasO;
		p.paramOpt = pOpt;
		p.paramIsCell = pCell;
		return p;
	}

	/** Try to evaluate pure constant expressions at compile time (constant folding). */
	static function tryFoldConst(e:Expr):Null<{val:Dynamic}> {
		if (e == null) return null;
		return switch (Tools.expr(e)) {
			case EConst(c):
				switch (c) {
					case CInt(v): {val: v};
					case CFloat(f): {val: f};
					case CString(s): {val: s};
					case CBool(b): {val: b};
					case CNull: {val: null};
				}
			case EParent(inner):
				tryFoldConst(inner);
			case EUnop(op, _, inner):
				var iv = tryFoldConst(inner);
				if (iv == null) return null;
				switch (op) {
					case OpNeg if (iv.val is Int): {val: -Std.int(iv.val)};
					case OpNeg if (iv.val is Float): {val: -(iv.val : Float)};
					case OpNot: {val: iv.val != true};
					case OpNegBits if (iv.val is Int): {val: ~Std.int(iv.val)};
					default: null;
				}
			case EBinop(op, e1, e2):
				var v1 = tryFoldConst(e1);
				if (v1 == null) return null;
				var v2 = tryFoldConst(e2);
				if (v2 == null) return null;
				var a:Dynamic = v1.val;
				var b:Dynamic = v2.val;
				switch (op) {
					case OpAdd if ((a is Int) && (b is Int)): {val: Std.int(a) + Std.int(b)};
					case OpAdd if ((a is Float) && (b is Float)): {val: (a:Float) + (b:Float)};
					case OpAdd if ((a is String) && (b is String)): {val: (a:String) + (b:String)};
					case OpSub if ((a is Int) && (b is Int)): {val: Std.int(a) - Std.int(b)};
					case OpSub if ((a is Float) && (b is Float)): {val: (a:Float) - (b:Float)};
					case OpMult if ((a is Int) && (b is Int)): {val: Std.int(a) * Std.int(b)};
					case OpMult if ((a is Float) && (b is Float)): {val: (a:Float) * (b:Float)};
					case OpDiv if ((a is Float) && (b is Float) && (b:Float) != 0): {val: (a:Float) / (b:Float)};
					case OpAnd if ((a is Int) && (b is Int)): {val: Std.int(a) & Std.int(b)};
					case OpOr if ((a is Int) && (b is Int)): {val: Std.int(a) | Std.int(b)};
					case OpXor if ((a is Int) && (b is Int)): {val: Std.int(a) ^ Std.int(b)};
					case OpShl if ((a is Int) && (b is Int)): {val: Std.int(a) << Std.int(b)};
					case OpShr if ((a is Int) && (b is Int)): {val: Std.int(a) >> Std.int(b)};
					default: null;
				}
			default: null;
		}
	}

	function emitConstVal(val:Dynamic, dst:Int):Void {
		if (val == null) {
			emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
		} else if (val is Bool) {
			emit(OpCode.abc((val : Bool) ? OP_LOAD_TRUE : OP_LOAD_FALSE, dst, 0, 0));
		} else if (val is Int) {
			var iv:Int = Std.int(val);
			if (iv >= -32768 && iv <= 32767) {
				emit(OpCode.asbx(OP_LOAD_INT, dst, iv));
			} else {
				emit(OpCode.abx(OP_LOAD_K, dst, addConst(iv)));
			}
		} else {
			emit(OpCode.abx(OP_LOAD_K, dst, addConst(val)));
		}
	}

	/** Compiles the top-level chunk without incrementing scopeDepth for the root EBlock. */
	function compileTopExpr(e:Expr, dst:Int):Void {
		switch (Tools.expr(e)) {
			case EBlock(el):
				if (el.length == 0) {
					emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
					return;
				}
				var last = el.length - 1;
				for (i in 0...el.length) {
					var savedReg = regTop;
					var localsBefore = locals.length;
					if (i == last) {
						compileExpr(el[i], dst, true);
					} else {
						var tmp = allocReg();
						compileExpr(el[i], tmp, false);
					}
					if (locals.length == localsBefore) {
						regTop = savedReg;
					} else {
						var minTop = locals[locals.length - 1].reg + 1;
						regTop = savedReg > minTop ? savedReg : minTop;
					}
				}
			default:
				compileExpr(e, dst, true);
		}
	}

	/** Compile an expression into register `dst`. If `needResult` is false, caller discards `dst`. */
	function compileExpr(e:Expr, dst:Int, needResult:Bool):Void {
		if (e == null) {
			if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
			return;
		}
		recordLine(e);

		// Constant folding for pure expressions
		var folded = tryFoldConst(e);
		if (folded != null) {
			if (needResult) emitConstVal(folded.val, dst);
			return;
		}

		switch (Tools.expr(e)) {
			case EPackage(_) | EImport(_, _, _, _) | EClass(_, _, _, _, _, _) | EEnum(_, _) | ERegex(_, _):
				var idx = addExpr(e);
				emit(OpCode.abx(OP_EXEC_AST, dst, idx));

			case EConst(c):
				if (!needResult) return;
				switch (c) {
					case CInt(v): emitConstVal(v, dst);
					case CFloat(f): emitConstVal(f, dst);
					case CString(s): emitConstVal(s, dst);
					case CBool(b): emitConstVal(b, dst);
					case CNull: emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
				}

			case EParent(inner):
				compileExpr(inner, dst, needResult);

			case ECheckType(inner, _):
				compileExpr(inner, dst, needResult);

			case ECast(inner, _):
				compileExpr(inner, dst, true);
				emit(OpCode.abc(OP_CAST, dst, dst, 0));

			case EIdent(id):
				if (!needResult) return;
				var lv = findLocal(id);
				if (lv != null) {
					if (lv.isCell) {
						emit(OpCode.abc(OP_GET_CELL, dst, lv.reg, 0));
					} else if (lv.reg != dst) {
						emit(OpCode.abc(OP_MOVE, dst, lv.reg, 0));
					}
				} else {
					var up = resolveUpvalue(id);
					if (up >= 0) {
						emit(OpCode.abc(OP_GET_UPVAL, dst, up, 0));
					} else {
						emit(OpCode.abx(OP_GET_GLOBAL, dst, addName(id)));
					}
				}

			case EVar(n, _, initExpr, isPublic, isStatic, _, _, _, getter, setter, _):
				// Property accessors delegate to AST (rare; keeps full Property semantics)
				if (getter != null || setter != null) {
					var idx = addExpr(e);
					emit(OpCode.abx(OP_EXEC_AST, dst, idx));
					return;
				}
				var isGlobalDef = (fnDepth == 0) && (scopeDepth == 0 || !topLevelVars.exists(n));
				if (isGlobalDef) {
					if (scopeDepth == 0) topLevelVars.set(n, true);
					var saved = regTop;
					var valReg = allocReg();
					if (initExpr != null) {
						compileExpr(initExpr, valReg, true);
					} else {
						emit(OpCode.abc(OP_LOAD_NULL, valReg, 0, 0));
					}
					var flags = (isPublic == true ? 1 : 0) | (isStatic == true ? 2 : 0);
					emit(OpCode.abx(OP_DEF_GLOBAL, valReg, addName(n)));
					emit(flags);
					freeTo(saved);
				} else {
					// Compile initializer BEFORE declaring local so `var x = x + 1` reads outer `x`
					var initReg = allocReg();
					if (initExpr != null) {
						compileExpr(initExpr, initReg, true);
					} else {
						emit(OpCode.abc(OP_LOAD_NULL, initReg, 0, 0));
					}
					var isCell = capturedNames.exists(n);
					if (isCell) {
						var lv = declareLocal(n, true);
						emit(OpCode.abc(OP_NEW_CELL, lv.reg, initReg, 0));
						regTop = lv.reg + 1;
					} else {
						locals.push({name: n, reg: initReg, scopeDepth: scopeDepth, isCell: false});
						regTop = initReg + 1;
					}
				}
				if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));

			case EBlock(el):
				if (el.length == 0) {
					if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
					return;
				}
				var savedScope = pushScope();
				var last = el.length - 1;
				for (i in 0...el.length) {
					var savedReg = regTop;
					var localsBefore = locals.length;
					if (i == last) {
						compileExpr(el[i], dst, needResult);
					} else {
						var tmp = allocReg();
						compileExpr(el[i], tmp, false);
					}
					if (locals.length == localsBefore) {
						regTop = savedReg;
					} else {
						var minTop = locals[locals.length - 1].reg + 1;
						regTop = savedReg > minTop ? savedReg : minTop;
					}
				}
				popScope(savedScope);

			case EField(objExpr, f, safe):
				compileFieldGet(e, objExpr, f, safe == true, dst);

			case EBinop(op, e1, e2):
				compileBinop(op, e1, e2, dst, needResult);

			case EUnop(op, prefix, inner):
				compileUnop(op, prefix, inner, dst, needResult);

			case ECall(callee, params):
				compileCall(callee, params, dst);

			case EIf(cond, e1, e2):
				compileIf(cond, e1, e2, dst, needResult);

			case ETernary(cond, e1, e2):
				compileIf(cond, e1, e2, dst, needResult);

			case EWhile(cond, body):
				compileWhile(cond, body);
				if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));

			case EDoWhile(cond, body):
				compileDoWhile(cond, body);
				if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));

			case EFor(v, itExpr, body, ithv):
				compileFor(v, itExpr, body, ithv);
				if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));

			case EBreak:
				if (loops.length == 0) {
					var idx = addExpr(e);
					emit(OpCode.abx(OP_EXEC_AST, dst, idx));
					return;
				}
				var loop = loops[loops.length - 1];
				if (bypassDepth > loop.bypassDepth) {
					emit(OpCode.abc(OP_SET_BYPASS, loop.bypassDepth > 0 ? 1 : 0, 0, 0));
				}
				loop.breakPatches.push(emitJump(OP_JMP, 0));

			case EContinue:
				if (loops.length == 0) {
					var idx = addExpr(e);
					emit(OpCode.abx(OP_EXEC_AST, dst, idx));
					return;
				}
				var loop = loops[loops.length - 1];
				if (bypassDepth > loop.bypassDepth) {
					emit(OpCode.abc(OP_SET_BYPASS, loop.bypassDepth > 0 ? 1 : 0, 0, 0));
				}
				if (loop.continueTarget >= 0) {
					var pc = emitJump(OP_JMP, 0);
					patchJump(pc, loop.continueTarget);
				} else {
					loop.continuePatches.push(emitJump(OP_JMP, 0));
				}

			case EReturn(retExpr):
				var saved = regTop;
				if (retExpr != null) {
					var r = allocReg();
					compileExpr(retExpr, r, true);
					if (bypassDepth > 0) emit(OpCode.abc(OP_SET_BYPASS, 0, 0, 0));
					emit(OpCode.abc(OP_RETURN, r, 0, 0));
				} else {
					if (bypassDepth > 0) emit(OpCode.abc(OP_SET_BYPASS, 0, 0, 0));
					emit(OpCode.abc(OP_RETURN_NULL, 0, 0, 0));
				}
				freeTo(saved);

			case EFunction(params, fexpr, name, _, isPublic, isStatic, _, _, _, _):
				// Self-recursive local function: declare local cell BEFORE compiling child so child can capture it
				var localFn:Null<LocalVar> = null;
				if (name != null && fnDepth > 0) {
					localFn = declareLocal(name, true);
					emit(OpCode.abc(OP_NEW_CELL, localFn.reg, 255, 0));
				}
				var childCaptured = new Map<String, Bool>();
				collectCaptured(fexpr, false, childCaptured);
				var child = new Compiler(this, fnDepth + 1, childCaptured);
				child.origin = origin;
				var childProto = child.compileFunctionBody(params, fexpr, name);
				var pIdx = addProto(childProto);
				emit(OpCode.abx(OP_CLOSURE, dst, pIdx));

				if (name != null) {
					if (fnDepth == 0) {
						topLevelVars.set(name, true);
						var flags = (isPublic == true ? 1 : 0) | (isStatic == true ? 2 : 0) | 4; // bit 2 = overwrite static ok
						emit(OpCode.abx(OP_DEF_GLOBAL, dst, addName(name)));
						emit(flags);
					} else if (localFn != null) {
						emit(OpCode.abc(OP_SET_CELL, localFn.reg, dst, 0));
					}
				}

			case EArray(arrExpr, idxExpr):
				var saved = regTop;
				var rArr = evalToReg(arrExpr);
				var rIdx = evalToReg(idxExpr);
				emit(OpCode.abc(OP_GET_INDEX, dst, rArr, rIdx));
				freeTo(saved);

			case EArrayDecl(arr, wantedType):
				compileArrayOrMapDecl(e, arr, wantedType, dst);

			case ENew(cl, params, _):
				var saved = regTop;
				var argc = params.length;
				if (argc > 250) throw new CompileFallback();
				var base = argc > 0 ? allocRegs(argc) : 0;
				for (i in 0...argc) {
					compileExpr(params[i], base + i, true);
				}
				emit(OpCode.abc(OP_NEW, dst, base, argc));
				emit(addName(cl));
				freeTo(saved);

			case EThrow(tExpr):
				var saved = regTop;
				var r = evalToReg(tExpr);
				emit(OpCode.abc(OP_THROW, r, 0, 0));
				freeTo(saved);

			case ETry(tryExpr, errName, _, catchExpr):
				compileTry(tryExpr, errName, catchExpr, dst, needResult);

			case EObject(fl):
				var saved = regTop;
				var objReg = allocReg();
				emit(OpCode.abc(OP_NEW_OBJECT, objReg, 0, 0));
				var vReg = allocReg();
				for (f in fl) {
					compileExpr(f.e, vReg, true);
					emit(OpCode.abc(OP_SET_OBJ_FIELD, objReg, vReg, 0));
					emit(addName(f.name));
				}
				if (dst != objReg) emit(OpCode.abc(OP_MOVE, dst, objReg, 0));
				freeTo(saved);

			case ESwitch(subj, cases, defExpr):
				compileSwitch(subj, cases, defExpr, dst, needResult);

			case EMeta(metaName, _, inner):
				if (metaName == ":bypassAccessor") {
					var wasBypass = bypassDepth > 0;
					if (!wasBypass) emit(OpCode.abc(OP_SET_BYPASS, 1, 0, 0));
					bypassDepth++;
					var startPc = code.length;
					compileExpr(inner, dst, needResult);
					var endPc = code.length;
					bypassDepth--;
					if (!wasBypass) {
						emit(OpCode.abc(OP_SET_BYPASS, 0, 0, 0));
						tryTable.push({
							startPc: startPc,
							endPc: endPc,
							catchPc: -1,
							errReg: 0,
							isBypassCleanup: true,
							savedBypass: false
						});
					}
				} else {
					compileExpr(inner, dst, needResult);
				}
		}
	}

	/** Evaluates `e` into a register; if `e` is an uncaptured local, returns its register directly with 0 moves! */
	function evalToReg(e:Expr):Int {
		switch (Tools.expr(e)) {
			case EIdent(id):
				var lv = findLocal(id);
				if (lv != null && !lv.isCell) return lv.reg;
			case EParent(inner):
				return evalToReg(inner);
			default:
		}
		var r = allocReg();
		compileExpr(e, r, true);
		return r;
	}

	/** Returns qualified dot-path if `e` is a pure chain of non-local identifiers (e.g. `flixel.FlxG`). */
	function tryStaticIdentPath(e:Expr):Null<String> {
		return switch (Tools.expr(e)) {
			case EIdent(id):
				if (findLocal(id) != null || resolveUpvalue(id) >= 0) null else id;
			case EField(inner, f, _):
				var p = tryStaticIdentPath(inner);
				p != null ? p + "." + f : null;
			default: null;
		}
	}

	function compileFieldGet(fullNode:Expr, objExpr:Expr, f:String, safe:Bool, dst:Int):Void {
		var saved = regTop;
		var staticParent = tryStaticIdentPath(objExpr);
		if (staticParent != null) {
			// Qualified path candidate (e.g. `flixel.FlxG` or `boyfriend.x`):
			// Evaluate parent non-throwing if it's a root ident, then OP_GET_FIELD_PATH falls back to Type.resolveClass
			var rObj = allocReg();
			compileFieldPathRoot(objExpr, rObj);
			emit(OpCode.abc(OP_GET_FIELD_PATH, dst, rObj, safe ? 1 : 0));
			emit(addName(f));
			emit(addName(staticParent + "." + f));
		} else {
			var rObj = evalToReg(objExpr);
			emit(OpCode.abc(OP_GET_FIELD_K, dst, rObj, safe ? 1 : 0));
			emit(addName(f));
		}
		freeTo(saved);
	}

	function compileFieldPathRoot(e:Expr, dst:Int):Void {
		switch (Tools.expr(e)) {
			case EIdent(id):
				emit(OpCode.abx(OP_GET_GLOBAL_OPT, dst, addName(id)));
			case EField(inner, f, safe):
				var parentPath = tryStaticIdentPath(inner);
				var saved = regTop;
				var rObj = allocReg();
				compileFieldPathRoot(inner, rObj);
				emit(OpCode.abc(OP_GET_FIELD_PATH, dst, rObj, safe == true ? 1 : 2)); // flag 2 = soft (return null on unresolved prefix)
				emit(addName(f));
				emit(addName(parentPath + "." + f));
				freeTo(saved);
			default:
				compileExpr(e, dst, true);
		}
	}

	function compileBinop(op:Binop, e1:Expr, e2:Expr, dst:Int, needResult:Bool):Void {
		switch (op) {
			case OpAssign:
				compileAssign(e1, e2, dst, needResult);
				return;

			case OpAddAssign | OpSubAssign | OpMultAssign | OpDivAssign | OpModAssign | OpAndAssign | OpOrAssign | OpXorAssign | OpShlAssign | OpShrAssign | OpUshrAssign | OpNcoalAssign:
				compileCompoundAssign(op, e1, e2, dst, needResult);
				return;

			case OpBoolAnd:
				var saved = regTop;
				var tmp = allocReg();
				compileExpr(e1, tmp, true);
				var jmpFalse = emitJump(OP_JMP_FALSE, tmp);
				compileExpr(e2, tmp, true);
				emit(OpCode.abc(OP_TO_BOOL, dst, tmp, 0));
				var jmpEnd = emitJump(OP_JMP, 0);
				patchJump(jmpFalse, code.length);
				emit(OpCode.abc(OP_LOAD_FALSE, dst, 0, 0));
				patchJump(jmpEnd, code.length);
				freeTo(saved);
				return;

			case OpBoolOr:
				var saved = regTop;
				var tmp = allocReg();
				compileExpr(e1, tmp, true);
				var jmpTrue = emitJump(OP_JMP_TRUE, tmp);
				compileExpr(e2, tmp, true);
				emit(OpCode.abc(OP_TO_BOOL, dst, tmp, 0));
				var jmpEnd = emitJump(OP_JMP, 0);
				patchJump(jmpTrue, code.length);
				emit(OpCode.abc(OP_LOAD_TRUE, dst, 0, 0));
				patchJump(jmpEnd, code.length);
				freeTo(saved);
				return;

			case OpNcoal:
				var saved = regTop;
				var tmp = allocReg();
				compileExpr(e1, tmp, true);
				var jmpNotNull = emitJump(OP_JMP_NOT_NULL, tmp);
				compileExpr(e2, tmp, true);
				patchJump(jmpNotNull, code.length);
				if (dst != tmp) emit(OpCode.abc(OP_MOVE, dst, tmp, 0));
				freeTo(saved);
				return;

			case OpIs:
				var saved = regTop;
				var r1 = evalToReg(e1);
				switch (Tools.expr(e2)) {
					case EIdent("Int"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 0));
					case EIdent("Float"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 1));
					case EIdent("Bool"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 2));
					case EIdent("String"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 3));
					case EIdent("Dynamic"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 4));
					case EIdent("Class"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 5));
					case EIdent("Map") | EIdent("IMap"): emit(OpCode.abc(OP_IS_PRIM, dst, r1, 6));
					default:
						var r2 = evalToReg(e2);
						emit(OpCode.abc(OP_IS_TYPE, dst, r1, r2));
				}
				freeTo(saved);
				return;

			default:
		}

		var saved = regTop;
		var r1 = evalToReg(e1);
		var r2 = evalToReg(e2);
		var vmOp:OpCode = switch (op) {
			case OpAdd: OP_ADD;
			case OpSub: OP_SUB;
			case OpMult: OP_MUL;
			case OpDiv: OP_DIV;
			case OpMod: OP_MOD;
			case OpAnd: OP_BAND;
			case OpOr: OP_BOR;
			case OpXor: OP_BXOR;
			case OpShl: OP_SHL;
			case OpShr: OP_SHR;
			case OpUshr: OP_USHR;
			case OpEq: OP_EQ;
			case OpNeq: OP_NEQ;
			case OpLt: OP_LT;
			case OpLte: OP_LTE;
			case OpGt: OP_GT;
			case OpGte: OP_GTE;
			case OpInterval: OP_NEW_INT_ITER;
			default: throw new CompileFallback();
		};
		emit(OpCode.abc(vmOp, dst, r1, r2));
		freeTo(saved);
	}

	function compileAssign(lhs:Expr, rhs:Expr, dst:Int, needResult:Bool):Void {
		var saved = regTop;
		switch (Tools.expr(lhs)) {
			case EIdent(id):
				var lv = findLocal(id);
				if (lv != null) {
					if (lv.isCell) {
						var vReg = allocReg();
						compileExpr(rhs, vReg, true);
						emit(OpCode.abc(OP_SET_CELL, lv.reg, vReg, 0));
						if (needResult && dst != vReg) emit(OpCode.abc(OP_MOVE, dst, vReg, 0));
					} else {
						compileExpr(rhs, lv.reg, true);
						if (needResult && dst != lv.reg) emit(OpCode.abc(OP_MOVE, dst, lv.reg, 0));
					}
				} else {
					var up = resolveUpvalue(id);
					if (up >= 0) {
						var vReg = allocReg();
						compileExpr(rhs, vReg, true);
						emit(OpCode.abc(OP_SET_UPVAL, up, vReg, 0));
						if (needResult && dst != vReg) emit(OpCode.abc(OP_MOVE, dst, vReg, 0));
					} else {
						var vReg = needResult ? dst : allocReg();
						compileExpr(rhs, vReg, true);
						emit(OpCode.abx(OP_SET_GLOBAL, vReg, addName(id)));
					}
				}

			case EField(objExpr, f, safe):
				var vReg = allocReg();
				compileExpr(rhs, vReg, true);
				var rObj = evalToReg(objExpr);
				emit(OpCode.abc(OP_SET_FIELD_K, rObj, vReg, safe == true ? 1 : 0));
				emit(addName(f));
				if (needResult && dst != vReg) emit(OpCode.abc(OP_MOVE, dst, vReg, 0));

			case EArray(arrExpr, idxExpr):
				var vReg = allocReg();
				compileExpr(rhs, vReg, true);
				var rArr = evalToReg(arrExpr);
				var rIdx = evalToReg(idxExpr);
				emit(OpCode.abc(OP_SET_INDEX, rArr, rIdx, vReg));
				if (needResult && dst != vReg) emit(OpCode.abc(OP_MOVE, dst, vReg, 0));

			default:
				throw new CompileFallback();
		}
		freeTo(saved);
	}

	static function assignOpToVmOp(op:Binop):OpCode {
		return switch (op) {
			case OpAddAssign: OP_ADD;
			case OpSubAssign: OP_SUB;
			case OpMultAssign: OP_MUL;
			case OpDivAssign: OP_DIV;
			case OpModAssign: OP_MOD;
			case OpAndAssign: OP_BAND;
			case OpOrAssign: OP_BOR;
			case OpXorAssign: OP_BXOR;
			case OpShlAssign: OP_SHL;
			case OpShrAssign: OP_SHR;
			case OpUshrAssign: OP_USHR;
			default: OP_NOP;
		}
	}

	function emitCompoundMath(op:Binop, curReg:Int, rhsExpr:Expr, outReg:Int):Void {
		if (op == OpNcoalAssign) {
			if (outReg != curReg) emit(OpCode.abc(OP_MOVE, outReg, curReg, 0));
			var jmpNotNull = emitJump(OP_JMP_NOT_NULL, outReg);
			compileExpr(rhsExpr, outReg, true);
			patchJump(jmpNotNull, code.length);
		} else {
			// Fast integer constant add/sub (x += 1, x -= 1)
			if (op == OpAddAssign || op == OpSubAssign) {
				var folded = tryFoldConst(rhsExpr);
				if (folded != null && (folded.val is Int)) {
					var delta:Int = op == OpAddAssign ? Std.int(folded.val) : -Std.int(folded.val);
					if (delta >= -32768 && delta <= 32767) {
						if (outReg != curReg) emit(OpCode.abc(OP_MOVE, outReg, curReg, 0));
						emit(OpCode.asbx(OP_ADD_INT_K, outReg, delta));
						return;
					}
				}
			}
			var saved = regTop;
			var rRhs = evalToReg(rhsExpr);
			emit(OpCode.abc(assignOpToVmOp(op), outReg, curReg, rRhs));
			freeTo(saved);
		}
	}

	function compileCompoundAssign(op:Binop, lhs:Expr, rhs:Expr, dst:Int, needResult:Bool):Void {
		var saved = regTop;
		switch (Tools.expr(lhs)) {
			case EIdent(id):
				var lv = findLocal(id);
				if (lv != null) {
					if (lv.isCell) {
						var cur = allocReg();
						emit(OpCode.abc(OP_GET_CELL, cur, lv.reg, 0));
						emitCompoundMath(op, cur, rhs, cur);
						emit(OpCode.abc(OP_SET_CELL, lv.reg, cur, 0));
						if (needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
					} else {
						emitCompoundMath(op, lv.reg, rhs, lv.reg);
						if (needResult && dst != lv.reg) emit(OpCode.abc(OP_MOVE, dst, lv.reg, 0));
					}
				} else {
					var up = resolveUpvalue(id);
					if (up >= 0) {
						var cur = allocReg();
						emit(OpCode.abc(OP_GET_UPVAL, cur, up, 0));
						emitCompoundMath(op, cur, rhs, cur);
						emit(OpCode.abc(OP_SET_UPVAL, up, cur, 0));
						if (needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
					} else {
						var cur = allocReg();
						var nameIdx = addName(id);
						emit(OpCode.abx(OP_GET_GLOBAL, cur, nameIdx));
						emitCompoundMath(op, cur, rhs, cur);
						emit(OpCode.abx(OP_SET_GLOBAL, cur, nameIdx));
						if (needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
					}
				}

			case EField(objExpr, f, safe):
				var rObj = evalToReg(objExpr);
				var jmpNull = -1;
				if (safe == true) {
					jmpNull = emitJump(OP_JMP_NULL, rObj);
				}
				var nameIdx = addName(f);
				var cur = allocReg();
				emit(OpCode.abc(OP_GET_FIELD_K, cur, rObj, 0));
				emit(nameIdx);
				emitCompoundMath(op, cur, rhs, cur);
				emit(OpCode.abc(OP_SET_FIELD_K, rObj, cur, 0));
				emit(nameIdx);
				if (needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
				if (jmpNull >= 0) {
					var jmpEnd = emitJump(OP_JMP, 0);
					patchJump(jmpNull, code.length);
					if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
					patchJump(jmpEnd, code.length);
				}

			case EArray(arrExpr, idxExpr):
				var rArr = evalToReg(arrExpr);
				var rIdx = evalToReg(idxExpr);
				var cur = allocReg();
				emit(OpCode.abc(OP_GET_INDEX, cur, rArr, rIdx));
				emitCompoundMath(op, cur, rhs, cur);
				emit(OpCode.abc(OP_SET_INDEX, rArr, rIdx, cur));
				if (needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));

			default:
				throw new CompileFallback();
		}
		freeTo(saved);
	}

	function compileUnop(op:Unop, prefix:Bool, inner:Expr, dst:Int, needResult:Bool):Void {
		switch (op) {
			case OpNot:
				var saved = regTop;
				var r = evalToReg(inner);
				emit(OpCode.abc(OP_NOT, dst, r, 0));
				freeTo(saved);
			case OpNeg:
				var saved = regTop;
				var r = evalToReg(inner);
				emit(OpCode.abc(OP_NEG, dst, r, 0));
				freeTo(saved);
			case OpNegBits:
				var saved = regTop;
				var r = evalToReg(inner);
				emit(OpCode.abc(OP_BNOT, dst, r, 0));
				freeTo(saved);
			case OpIncrement | OpDecrement:
				compileIncrement(inner, prefix, op == OpIncrement ? 1 : -1, dst, needResult);
			default:
				throw new CompileFallback();
		}
	}

	function compileIncrement(target:Expr, prefix:Bool, delta:Int, dst:Int, needResult:Bool):Void {
		var saved = regTop;
		switch (Tools.expr(target)) {
			case EIdent(id):
				var lv = findLocal(id);
				if (lv != null) {
					if (lv.isCell) {
						var cur = allocReg();
						emit(OpCode.abc(OP_GET_CELL, cur, lv.reg, 0));
						if (!prefix && needResult) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
						emit(OpCode.asbx(OP_ADD_INT_K, cur, delta));
						emit(OpCode.abc(OP_SET_CELL, lv.reg, cur, 0));
						if (prefix && needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
					} else {
						if (!prefix && needResult && dst != lv.reg) emit(OpCode.abc(OP_MOVE, dst, lv.reg, 0));
						emit(OpCode.asbx(OP_ADD_INT_K, lv.reg, delta));
						if (prefix && needResult && dst != lv.reg) emit(OpCode.abc(OP_MOVE, dst, lv.reg, 0));
					}
				} else {
					var up = resolveUpvalue(id);
					if (up >= 0) {
						var cur = allocReg();
						emit(OpCode.abc(OP_GET_UPVAL, cur, up, 0));
						if (!prefix && needResult) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
						emit(OpCode.asbx(OP_ADD_INT_K, cur, delta));
						emit(OpCode.abc(OP_SET_UPVAL, up, cur, 0));
						if (prefix && needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
					} else {
						var cur = allocReg();
						var nameIdx = addName(id);
						emit(OpCode.abx(OP_GET_GLOBAL, cur, nameIdx));
						if (!prefix && needResult) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
						emit(OpCode.asbx(OP_ADD_INT_K, cur, delta));
						emit(OpCode.abx(OP_SET_GLOBAL, cur, nameIdx));
						if (prefix && needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
					}
				}

			case EField(objExpr, f, safe):
				var rObj = evalToReg(objExpr);
				var jmpNull = safe == true ? emitJump(OP_JMP_NULL, rObj) : -1;
				var nameIdx = addName(f);
				var cur = allocReg();
				emit(OpCode.abc(OP_GET_FIELD_K, cur, rObj, 0));
				emit(nameIdx);
				if (!prefix && needResult) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
				emit(OpCode.asbx(OP_ADD_INT_K, cur, delta));
				emit(OpCode.abc(OP_SET_FIELD_K, rObj, cur, 0));
				emit(nameIdx);
				if (prefix && needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
				if (jmpNull >= 0) {
					var jmpEnd = emitJump(OP_JMP, 0);
					patchJump(jmpNull, code.length);
					if (needResult) emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
					patchJump(jmpEnd, code.length);
				}

			case EArray(arrExpr, idxExpr):
				var rArr = evalToReg(arrExpr);
				var rIdx = evalToReg(idxExpr);
				var cur = allocReg();
				emit(OpCode.abc(OP_GET_INDEX, cur, rArr, rIdx));
				if (!prefix && needResult) emit(OpCode.abc(OP_MOVE, dst, cur, 0));
				emit(OpCode.asbx(OP_ADD_INT_K, cur, delta));
				emit(OpCode.abc(OP_SET_INDEX, rArr, rIdx, cur));
				if (prefix && needResult && dst != cur) emit(OpCode.abc(OP_MOVE, dst, cur, 0));

			default:
				throw new CompileFallback();
		}
		freeTo(saved);
	}

	function compileCall(callee:Expr, params:Array<Expr>, dst:Int):Void {
		var saved = regTop;
		var argc = params.length;
		if (argc > 240) throw new CompileFallback();

		switch (Tools.expr(callee)) {
			case EField(objExpr, f, safe):
				var base = allocRegs(1 + argc);
				var staticParent = tryStaticIdentPath(objExpr);
				if (staticParent != null) {
					compileFieldPathRoot(objExpr, base);
				} else {
					compileExpr(objExpr, base, true);
				}
				var jmpNull = -1;
				if (safe == true) {
					jmpNull = emitJump(OP_JMP_NULL, base);
				}
				for (i in 0...argc) {
					compileExpr(params[i], base + 1 + i, true);
				}
				emit(OpCode.abc(OP_CALL_METHOD, dst, base, argc));
				emit(addName(f) | (safe == true ? (1 << 30) : 0));
				emit(methodIcCount++);
				if (jmpNull >= 0) {
					var jmpEnd = emitJump(OP_JMP, 0);
					patchJump(jmpNull, code.length);
					emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
					patchJump(jmpEnd, code.length);
				}
			default:
				var base = allocRegs(1 + argc);
				compileExpr(callee, base, true);
				for (i in 0...argc) {
					compileExpr(params[i], base + 1 + i, true);
				}
				emit(OpCode.abc(OP_CALL, dst, base, argc));
		}
		freeTo(saved);
	}

	/** Emit a conditional jump: if `jumpOnTrue` is false, jumps when `cond` is NOT true; else jumps when `cond` IS true. Uses fused OP_JMP_CMP for comparisons! */
	function emitCondJump(cond:Expr, jumpOnTrue:Bool):Int {
		var unwrapped = cond;
		while (unwrapped != null) {
			switch (Tools.expr(unwrapped)) {
				case EParent(inner): unwrapped = inner;
				default: break;
			}
		}
		switch (Tools.expr(unwrapped)) {
			case EBinop(op, e1, e2):
				var cmpKind = switch (op) {
					case OpEq: 0;
					case OpNeq: 1;
					case OpLt: 2;
					case OpLte: 3;
					case OpGt: 4;
					case OpGte: 5;
					default: -1;
				};
				if (cmpKind >= 0) {
					var saved = regTop;
					var r1 = evalToReg(e1);
					var r2 = evalToReg(e2);
					var pc = emit(OpCode.abc(OP_JMP_CMP, cmpKind | (jumpOnTrue ? 8 : 0), r1, r2));
					emit(0); // signed 32-bit offset placeholder
					freeTo(saved);
					return pc;
				}
			default:
		}
		var saved = regTop;
		var rCond = evalToReg(cond);
		var pc = emitJump(jumpOnTrue ? OP_JMP_TRUE : OP_JMP_FALSE, rCond);
		freeTo(saved);
		return pc;
	}

	function compileIf(cond:Expr, e1:Expr, e2:Null<Expr>, dst:Int, needResult:Bool):Void {
		var folded = tryFoldConst(cond);
		if (folded != null) {
			if (folded.val == true) {
				compileExpr(e1, dst, needResult);
			} else if (e2 != null) {
				compileExpr(e2, dst, needResult);
			} else if (needResult) {
				emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
			}
			return;
		}
		var jmpFalse = emitCondJump(cond, false);

		compileExpr(e1, dst, needResult);
		if (e2 != null || needResult) {
			var jmpEnd = emitJump(OP_JMP, 0);
			patchJump(jmpFalse, code.length);
			if (e2 != null) {
				compileExpr(e2, dst, needResult);
			} else {
				emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
			}
			patchJump(jmpEnd, code.length);
		} else {
			patchJump(jmpFalse, code.length);
		}
	}

	function compileWhile(cond:Expr, body:Expr):Void {
		var loopStart = code.length;
		var jmpExit = emitCondJump(cond, false);

		var loop:LoopCtx = {
			breakPatches: [],
			continuePatches: [],
			continueTarget: loopStart,
			bypassDepth: bypassDepth
		};
		loops.push(loop);

		var savedLocals = pushScope();
		var bodyReg = allocReg();
		compileExpr(body, bodyReg, false);
		popScope(savedLocals);

		var backJmp = emitJump(OP_JMP, 0);
		patchJump(backJmp, loopStart);

		var endPc = code.length;
		patchJump(jmpExit, endPc);
		for (bp in loop.breakPatches) patchJump(bp, endPc);
		loops.pop();
	}

	function compileDoWhile(cond:Expr, body:Expr):Void {
		var loopStart = code.length;
		var loop:LoopCtx = {
			breakPatches: [],
			continuePatches: [],
			continueTarget: -1,
			bypassDepth: bypassDepth
		};
		loops.push(loop);

		var savedLocals = pushScope();
		var bodyReg = allocReg();
		compileExpr(body, bodyReg, false);
		popScope(savedLocals);

		var condPc = code.length;
		for (cp in loop.continuePatches) patchJump(cp, condPc);

		var backJmp = emitCondJump(cond, true);
		patchJump(backJmp, loopStart);

		var endPc = code.length;
		for (bp in loop.breakPatches) patchJump(bp, endPc);
		loops.pop();
	}

	function compileFor(v:String, itExpr:Expr, body:Expr, ithv:Null<String>):Void {
		var savedLocals = pushScope();
		var vCaptured = capturedNames.exists(v);

		// Fast path: `for (i in start...end)` when not key-value and not captured by a closure!
		if (ithv == null && !vCaptured) {
			switch (Tools.expr(itExpr)) {
				case EBinop(OpInterval, startExpr, endExpr):
					var base = allocRegs(2); // base = i, base + 1 = end
					compileExpr(startExpr, base, true);
					compileExpr(endExpr, base + 1, true);
					var prepJmp = emitJump(OP_FOR_INT_PREP, base);

					locals.push({name: v, reg: base, scopeDepth: scopeDepth, isCell: false});

					var loop:LoopCtx = {
						breakPatches: [],
						continuePatches: [],
						continueTarget: -1,
						bypassDepth: bypassDepth
					};
					loops.push(loop);

					var bodyStart = code.length;
					var bodyReg = allocReg();
					compileExpr(body, bodyReg, false);

					var stepPc = code.length;
					for (cp in loop.continuePatches) patchJump(cp, stepPc);
					var stepJmp = emitJump(OP_FOR_INT_STEP, base);
					patchJump(stepJmp, bodyStart);

					var endPc = code.length;
					patchJump(prepJmp, endPc);
					for (bp in loop.breakPatches) patchJump(bp, endPc);
					loops.pop();
					popScope(savedLocals);
					return;
				default:
			}
		}

		// General path (includes fast Array iteration without ArrayIterator allocation!)
		var isKv = ithv != null;
		// base = iter/array, base+1 = state/index, base+2 = val (or key if kv), base+3 = val (if kv)
		var base = allocRegs(isKv ? 4 : 3);
		compileExpr(itExpr, base, true);
		emit(OpCode.abc(OP_ITER_INIT, base, isKv ? 1 : 0, 0));

		var loop:LoopCtx = {
			breakPatches: [],
			continuePatches: [],
			continueTarget: -1,
			bypassDepth: bypassDepth
		};
		loops.push(loop);

		var nextPc = code.length;
		var nextJmp = emitJump(isKv ? OP_ITER_NEXT_KV : OP_ITER_NEXT, base);

		var kvCaptured = isKv && capturedNames.exists(ithv);
		var innerLocals = pushScope();
		if (isKv) {
			if (kvCaptured) {
				var cKey = declareLocal(ithv, true);
				emit(OpCode.abc(OP_NEW_CELL, cKey.reg, base + 2, 0));
			} else {
				locals.push({name: ithv, reg: base + 2, scopeDepth: scopeDepth, isCell: false});
			}
			if (vCaptured) {
				var cVal = declareLocal(v, true);
				emit(OpCode.abc(OP_NEW_CELL, cVal.reg, base + 3, 0));
			} else {
				locals.push({name: v, reg: base + 3, scopeDepth: scopeDepth, isCell: false});
			}
		} else {
			if (vCaptured) {
				var cVal = declareLocal(v, true);
				emit(OpCode.abc(OP_NEW_CELL, cVal.reg, base + 2, 0));
			} else {
				locals.push({name: v, reg: base + 2, scopeDepth: scopeDepth, isCell: false});
			}
		}

		var bodyReg = allocReg();
		compileExpr(body, bodyReg, false);
		popScope(innerLocals);

		for (cp in loop.continuePatches) patchJump(cp, nextPc);
		var backJmp = emitJump(OP_JMP, 0);
		patchJump(backJmp, nextPc);

		var endPc = code.length;
		patchJump(nextJmp, endPc);
		for (bp in loop.breakPatches) patchJump(bp, endPc);
		loops.pop();
		popScope(savedLocals);
	}

	function compileArrayOrMapDecl(fullNode:Expr, arr:Array<Expr>, wantedType:Null<CType>, dst:Int):Void {
		var isMap = false;
		var keyHint = 0; // 0=auto, 1=String, 2=Int, 3=Enum, 4=Object
		if (wantedType != null) {
			isMap = switch (wantedType) {
				case CTPath(["Map"], [_, _]) | CTPath(["StringMap"], [_]) | CTPath(["IntMap"], [_]) | CTPath(["ObjectMap"], [_]) | CTPath(["EnumMap"], [_]): true;
				default: false;
			};
			if (isMap) {
				if (wantedType.match(CTPath(["Map"], [CTPath(["String"], _), _])) || wantedType.match(CTPath(["StringMap"], [_]))) {
					keyHint = 1;
				} else if (wantedType.match(CTPath(["Map"], [CTPath(["Int"], _), _])) || wantedType.match(CTPath(["IntMap"], [_]))) {
					keyHint = 2;
				} else if (wantedType.match(CTPath(["Map"], [CTPath(["Enum"], _), _])) || wantedType.match(CTPath(["EnumMap"], [_, _]))) {
					keyHint = 3;
				} else {
					keyHint = 4;
				}
			}
		}
		if (!isMap && arr.length > 0) {
			isMap = Tools.expr(arr[0]).match(EBinop(OpArrowFn, _, _));
		}

		if (isMap) {
			var count = arr.length;
			var saved = regTop;
			if (count <= 120) {
				var base = count > 0 ? allocRegs(count * 2) : 0;
				for (i in 0...count) {
					switch (Tools.expr(arr[i])) {
						case EBinop(OpArrowFn, kExpr, vExpr):
							compileExpr(kExpr, base + i * 2, true);
							compileExpr(vExpr, base + i * 2 + 1, true);
						default:
							throw new CompileFallback();
					}
				}
				emit(OpCode.abc(OP_NEW_MAP, dst, base, count));
				emit(keyHint);
			} else {
				var mapReg = allocReg();
				var startIdx = 0;
				if (keyHint == 0) {
					var firstBase = allocRegs(2);
					switch (Tools.expr(arr[0])) {
						case EBinop(OpArrowFn, kExpr, vExpr):
							compileExpr(kExpr, firstBase, true);
							compileExpr(vExpr, firstBase + 1, true);
						default:
							throw new CompileFallback();
					}
					emit(OpCode.abc(OP_NEW_MAP, mapReg, firstBase, 1));
					emit(0);
					startIdx = 1;
				} else {
					emit(OpCode.abc(OP_NEW_MAP, mapReg, 0, 0));
					emit(keyHint);
				}
				var kReg = allocReg();
				var vReg = allocReg();
				for (i in startIdx...count) {
					switch (Tools.expr(arr[i])) {
						case EBinop(OpArrowFn, kExpr, vExpr):
							compileExpr(kExpr, kReg, true);
							compileExpr(vExpr, vReg, true);
							emit(OpCode.abc(OP_SET_INDEX, mapReg, kReg, vReg));
						default:
							throw new CompileFallback();
					}
				}
				if (dst != mapReg) emit(OpCode.abc(OP_MOVE, dst, mapReg, 0));
			}
			freeTo(saved);
		} else {
			var count = arr.length;
			if (count > 240) {
				// Build incrementally for very large array literals
				var saved = regTop;
				var arrReg = allocReg();
				emit(OpCode.abc(OP_NEW_ARRAY, arrReg, 0, 0));
				var pushName = addName("push");
				var base = allocRegs(2);
				for (item in arr) {
					emit(OpCode.abc(OP_MOVE, base, arrReg, 0));
					compileExpr(item, base + 1, true);
					emit(OpCode.abc(OP_CALL_METHOD, base + 1, base, 1));
					emit(pushName);
					emit(methodIcCount++);
				}
				if (dst != arrReg) emit(OpCode.abc(OP_MOVE, dst, arrReg, 0));
				freeTo(saved);
				return;
			}
			var saved = regTop;
			var base = count > 0 ? allocRegs(count) : 0;
			for (i in 0...count) {
				compileExpr(arr[i], base + i, true);
			}
			emit(OpCode.abc(OP_NEW_ARRAY, dst, base, count));
			freeTo(saved);
		}
	}

	function compileTry(tryExpr:Expr, errName:String, catchExpr:Expr, dst:Int, needResult:Bool):Void {
		var saved = regTop;
		var resReg = needResult ? allocReg() : dst;
		var startPc = code.length;
		var savedTry = pushScope();
		compileExpr(tryExpr, resReg, needResult);
		popScope(savedTry);
		var endPc = code.length;
		var jmpAfterCatch = emitJump(OP_JMP, 0);

		var catchPc = code.length;
		var savedCatch = pushScope();
		var errLocal = declareLocal(errName);
		var errReg = errLocal.reg;
		if (errLocal.isCell) {
			// VM stores caught error into a temp reg, then wrap into cell
			var rawReg = allocReg();
			emit(OpCode.abc(OP_NEW_CELL, errLocal.reg, rawReg, 0));
			errReg = rawReg;
		}
		compileExpr(catchExpr, resReg, needResult);
		popScope(savedCatch);

		patchJump(jmpAfterCatch, code.length);
		if (needResult && dst != resReg) emit(OpCode.abc(OP_MOVE, dst, resReg, 0));
		freeTo(saved);
		tryTable.push({
			startPc: startPc,
			endPc: endPc,
			catchPc: catchPc,
			errReg: errReg,
			isBypassCleanup: false,
			savedBypass: false
		});
	}

	function compileSwitch(subj:Expr, cases:Array<SwitchCase>, defExpr:Null<Expr>, dst:Int, needResult:Bool):Void {
		var saved = regTop;
		var valReg = allocReg();
		compileExpr(subj, valReg, true);
		var endJumps:Array<Int> = [];

		for (c in cases) {
			var savedCaseLocals = pushScope();
			var bodyJumps:Array<Int> = [];
			var failJumps:Array<Int> = [];
			var hasEnumPattern = false;

			for (v in c.values) {
				switch (Tools.expr(v)) {
					case ECall(ce, cparams):
						switch (Tools.expr(ce)) {
							case EField(_, ctorName, _):
								hasEnumPattern = true;
								var paramCount = cparams.length;
								var paramBase = paramCount > 0 ? allocRegs(paramCount) : 0;
								// OP_MATCH_ENUM: A=valReg, B=paramBase, C=paramCount; word2=ctorNameIdx; word3=JMP_FALSE target
								emit(OpCode.abc(OP_MATCH_ENUM, valReg, paramBase, paramCount));
								emit(addName(ctorName));
								var jmpNoMatch = emitJump(OP_JMP, 0); // patched to skip if no match
								// Bind identifier pattern params into locals
								for (i in 0...paramCount) {
									switch (Tools.expr(cparams[i])) {
										case EIdent(pname):
											if (capturedNames.exists(pname)) {
												var lv = declareLocal(pname, true);
												emit(OpCode.abc(OP_NEW_CELL, lv.reg, paramBase + i, 0));
											} else {
												locals.push({name: pname, reg: paramBase + i, scopeDepth: scopeDepth, isCell: false});
											}
										default:
									}
								}
								bodyJumps.push(emitJump(OP_JMP, 0));
								patchJump(jmpNoMatch, code.length);
							default:
								var savedV = regTop;
								var tmp = allocReg();
								compileExpr(v, tmp, true);
								emit(OpCode.abc(OP_EQ, tmp, tmp, valReg));
								bodyJumps.push(emitJump(OP_JMP_TRUE, tmp));
								freeTo(savedV);
						}
					default:
						var savedV = regTop;
						var tmp = allocReg();
						compileExpr(v, tmp, true);
						emit(OpCode.abc(OP_EQ, tmp, tmp, valReg));
						bodyJumps.push(emitJump(OP_JMP_TRUE, tmp));
						freeTo(savedV);
				}
			}

			// None of the values matched -> jump to next case
			var skipCase = emitJump(OP_JMP, 0);

			var guardOrBodyPc = code.length;
			for (bj in bodyJumps) patchJump(bj, guardOrBodyPc);

			var guardFail = -1;
			if (c.hasGuard && c.guard != null) {
				var gReg = allocReg();
				compileExpr(c.guard, gReg, true);
				guardFail = emitJump(OP_JMP_FALSE, gReg);
			}

			compileExpr(c.expr, dst, needResult);
			endJumps.push(emitJump(OP_JMP, 0));

			var nextCasePc = code.length;
			patchJump(skipCase, nextCasePc);
			if (guardFail >= 0) patchJump(guardFail, nextCasePc);
			for (fj in failJumps) patchJump(fj, nextCasePc);
			popScope(savedCaseLocals);
		}

		if (defExpr != null) {
			compileExpr(defExpr, dst, needResult);
		} else if (needResult) {
			emit(OpCode.abc(OP_LOAD_NULL, dst, 0, 0));
		}

		var endPc = code.length;
		for (ej in endJumps) patchJump(ej, endPc);
		freeTo(saved);
	}
}
