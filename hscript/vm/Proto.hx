package hscript.vm;

import haxe.ds.Vector;
import hscript.Expr;

/**
 * Heap-allocated mutable cell for a local variable captured by a closure.
 */
@:structInit
final class UpvalueCell {
	public var val:Dynamic;
}

/**
 * Describes how a child function captures an upvalue from its enclosing frame.
 */
@:structInit
final class UpvalueDesc {
	/** If true, index is a register holding an UpvalueCell in the parent frame; if false, index is into parent's upvalues array. */
	public var isLocal:Bool;
	public var index:Int;
}

/**
 * Zero-cost exception handler table entry (active when startPc <= pc < endPc).
 */
@:structInit
final class TryHandler {
	public var startPc:Int;
	public var endPc:Int;
	public var catchPc:Int;
	public var errReg:Int;
	/** If true, this is a finally/cleanup handler for @:bypassAccessor (rethrows after restoring). */
	public var isBypassCleanup:Bool;
	public var savedBypass:Bool;
}

/**
 * Immutable compiled bytecode prototype for a script chunk or function.
 * Safe to cache and reuse across multiple Interp instances.
 */
final class Proto {
	public var code:Vector<Int>;
	public var consts:Vector<Dynamic>;
	public var names:Vector<String>;
	public var protos:Vector<Proto>;
	public var exprs:Vector<Expr>;
	public var upvalues:Vector<UpvalueDesc>;
	public var tryTable:Vector<TryHandler>;

	public var maxRegs:Int;
	public var paramCount:Int;
	public var minParams:Int;
	public var hasOpt:Bool;
	public var paramOpt:Vector<Bool>;
	public var paramIsCell:Vector<Bool>;
	public var name:Null<String>;

	/** RLE line info: lineStarts[i] is the first pc having line lineNums[i]. */
	public var origin:String;
	public var lineStarts:Vector<Int>;
	public var lineNums:Vector<Int>;

	/** Original AST root (used if compiler fell back or for debugging). */
	public var fallbackExpr:Null<Expr>;

	public function new() {
		origin = "hscript";
	}

	/** Binary-search RLE line table (only invoked on error or trace posInfos). */
	public function getLine(pc:Int):Int {
		if (lineStarts == null || lineStarts.length == 0)
			return 0;
		var lo = 0;
		var hi = lineStarts.length - 1;
		while (lo < hi) {
			var mid = (lo + hi + 1) >> 1;
			if (lineStarts[mid] <= pc)
				lo = mid;
			else
				hi = mid - 1;
		}
		return lineNums[lo];
	}
}

/**
 * Runtime closure pairing a compiled Proto with its captured upvalues and owning Interp.
 */
final class VmClosure {
	public final proto:Proto;
	public final upvalues:Vector<UpvalueCell>;
	public final interp:Interp;
	public var haxeFn:Dynamic;

	public function new(proto:Proto, upvalues:Vector<UpvalueCell>, interp:Interp) {
		this.proto = proto;
		this.upvalues = upvalues;
		this.interp = interp;
	}
}
