package hscript.vm;

import haxe.ds.Vector;
import hscript.Expr;

/**
 * Value tag for unboxed register slots (zero GC allocation for Int & Float math!).
 */
enum abstract RegTag(Int) from Int to Int {
	var T_DYN = 0;   // value lives in frame.regs[i]
	var T_INT = 1;   // unboxed Int lives in frame.iregs[i]
	var T_FLOAT = 2; // unboxed Float lives in frame.fregs[i]
}

/**
 * Global inline-cache slot kind (indexed directly by proto nameIdx).
 */
enum abstract GlobalCacheKind(Int) from Int to Int {
	var G_UNCACHED = 0;
	var G_LOCAL = 1;       // mutable variables map
	var G_PUBLIC = 2;      // publicVariables map
	var G_STATIC = 3;      // staticVariables map
	var G_CONST_VAL = 4;   // immutable Class / Function / Enum cached directly in values[idx]
	var G_SCRIPT_OBJ = 5;  // direct field/property on interp.scriptObject
	var G_SLOW = 6;        // custom class / getter / bypass / fallback
}

/**
 * Pooled unboxed register frame (zero allocations during hot frame updates).
 */
final class VmFrame {
	public var tags:Array<Int>;
	public var iregs:Array<Int>;
	public var fregs:Array<Float>;
	public var regs:Array<Dynamic>;
	public var capacity:Int;

	public function new(size:Int) {
		capacity = size;
		tags = new Array<Int>();
		iregs = new Array<Int>();
		fregs = new Array<Float>();
		regs = new Array<Dynamic>();
		ensureSize(size);
	}

	public inline function ensureSize(size:Int):Void {
		if (size > capacity || regs.length < size) {
			capacity = size;
			#if cpp
			cpp.NativeArray.setSize(tags, size);
			cpp.NativeArray.setSize(iregs, size);
			cpp.NativeArray.setSize(fregs, size);
			cpp.NativeArray.setSize(regs, size);
			#else
			tags.resize(size);
			iregs.resize(size);
			fregs.resize(size);
			regs.resize(size);
			#end
		}
	}
}

/**
 * Per-(Interp, Proto) inline cache for globals and static method calls.
 * Invalidated in O(1) via version counter whenever Interp cache invalidates.
 */
final class ProtoInlineCache {
	public var version:Int;
	public var gKinds:Array<Int>;
	public var gValues:Array<Dynamic>;
	public var mObjs:Array<Dynamic>;
	public var mFns:Array<Dynamic>;

	public function new(nameCount:Int, methodSlotCount:Int, version:Int) {
		this.version = version;
		gKinds = new Array<Int>();
		gValues = new Array<Dynamic>();
		mObjs = new Array<Dynamic>();
		mFns = new Array<Dynamic>();
		#if cpp
		cpp.NativeArray.setSize(gKinds, nameCount);
		cpp.NativeArray.setSize(gValues, nameCount);
		cpp.NativeArray.setSize(mObjs, methodSlotCount);
		cpp.NativeArray.setSize(mFns, methodSlotCount);
		#else
		gKinds.resize(nameCount);
		gValues.resize(nameCount);
		mObjs.resize(methodSlotCount);
		mFns.resize(methodSlotCount);
		#end
		for (i in 0...nameCount) gKinds[i] = 0;
	}

	public function reset(newVersion:Int):Void {
		version = newVersion;
		for (i in 0...gKinds.length) {
			gKinds[i] = 0;
			gValues[i] = null;
		}
		for (i in 0...mObjs.length) {
			mObjs[i] = null;
			mFns[i] = null;
		}
	}
}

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
	public var constTags:Vector<Int>;
	public var constInts:Vector<Int>;
	public var constFloats:Vector<Float>;
	public var names:Vector<String>;
	public var protos:Vector<Proto>;
	public var exprs:Vector<Expr>;
	public var upvalues:Vector<UpvalueDesc>;
	public var tryTable:Vector<TryHandler>;

	public var maxRegs:Int;
	public var methodIcCount:Int;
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
		methodIcCount = 0;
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
