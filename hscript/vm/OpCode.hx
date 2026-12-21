package hscript.vm;

/**
 * 32-bit packed register VM opcodes.
 *
 * Instruction formats:
 *   ABC  : [ C:8 | B:8 | A:8 | OP:8 ]
 *   ABx  : [ Bx:16     | A:8 | OP:8 ]  (Bx unsigned: 0..65535)
 *   AsBx : [ sBx:16    | A:8 | OP:8 ]  (sBx signed: -32768..32767, biased by +32768)
 */
enum abstract OpCode(Int) from Int to Int {
	// Loads & moves
	var OP_NOP = 0;
	var OP_MOVE = 1;            // R[A] = R[B]
	var OP_LOAD_NULL = 2;       // R[A] = null
	var OP_LOAD_TRUE = 3;       // R[A] = true
	var OP_LOAD_FALSE = 4;      // R[A] = false
	var OP_LOAD_INT = 5;        // R[A] = sBx (unboxed Int)
	var OP_LOAD_K = 6;          // R[A] = consts[Bx] (unboxed Int/Float or Dynamic)

	// Upvalues (captured locals)
	var OP_NEW_CELL = 7;        // R[A] = new UpvalueCell(R[B])  (if B == 255 -> null)
	var OP_GET_CELL = 8;        // R[A] = (R[B]:UpvalueCell).val
	var OP_SET_CELL = 9;        // (R[A]:UpvalueCell).val = R[B]
	var OP_GET_UPVAL = 10;      // R[A] = upvals[B].val
	var OP_SET_UPVAL = 11;      // upvals[A].val = R[B]

	// Globals / ScriptObject / Static / CustomClass variables (uses per-Interp GlobalCache indexed by Bx!)
	var OP_GET_GLOBAL = 12;     // R[A] = resolveGlobalCached(Bx, doException=true)
	var OP_GET_GLOBAL_OPT = 13; // R[A] = resolveGlobalCached(Bx, doException=false)
	var OP_SET_GLOBAL = 14;     // assignGlobalCached(Bx, R[A])
	var OP_DEF_GLOBAL = 15;     // define top-level var names[Bx] = R[A] (flags in next word)

	// Fields
	var OP_GET_FIELD_K = 20;    // 2-word: [A, B, safe] + [nameIdx]
	var OP_SET_FIELD_K = 21;    // 2-word: [A(obj), B(val), safe] + [nameIdx]

	// Indexing (Array / Map)
	var OP_GET_INDEX = 23;      // R[A] = indexGet(R[B], R[C])
	var OP_SET_INDEX = 24;      // indexSet(R[A], R[B], R[C])

	// Binary ops (R[A] = R[B] op R[C]) - unboxed fast paths!
	var OP_ADD = 25;
	var OP_SUB = 26;
	var OP_MUL = 27;
	var OP_DIV = 28;
	var OP_MOD = 29;
	var OP_BAND = 30;
	var OP_BOR = 31;
	var OP_BXOR = 32;
	var OP_SHL = 33;
	var OP_SHR = 34;
	var OP_USHR = 35;
	var OP_EQ = 36;
	var OP_NEQ = 37;
	var OP_LT = 38;
	var OP_LTE = 39;
	var OP_GT = 40;
	var OP_GTE = 41;
	var OP_IS_TYPE = 42;        // R[A] = checkIsType(R[B], R[C])
	var OP_IS_PRIM = 43;        // R[A] = checkIsPrim(R[B], C)
	var OP_NEW_INT_ITER = 44;   // R[A] = new IntIterator(R[B], R[C])

	// Specialized fast integer/float immediate add
	var OP_ADD_INT_K = 45;      // R[A] += sBx (unboxed!)

	// Unary ops
	var OP_NOT = 46;            // R[A] = (R[B] != true)
	var OP_NEG = 47;            // R[A] = -R[B] (unboxed!)
	var OP_BNOT = 48;           // R[A] = ~R[B] (unboxed!)
	var OP_TO_BOOL = 49;        // R[A] = (R[B] == true)

	// Control flow
	var OP_JMP = 50;            // pc += sBx
	var OP_JMP_FALSE = 51;      // if (R[A] != true) pc += sBx
	var OP_JMP_TRUE = 52;       // if (R[A] == true) pc += sBx
	var OP_JMP_NULL = 53;       // if (R[A] == null) pc += sBx
	var OP_JMP_NOT_NULL = 54;   // if (R[A] != null) pc += sBx

	// Fused compare-and-jump (2-word: [A(cmpKind), B(r1), C(r2)] + [signed 32-bit offset])
	// cmpKind: 0=EQ, 1=NEQ, 2=LT, 3=LTE, 4=GT, 5=GTE (jumps if comparison is FALSE!)
	//          8=EQ, 9=NEQ, 10=LT, 11=LTE, 12=GT, 13=GTE (jumps if comparison is TRUE!)
	var OP_JMP_CMP = 55;

	// Specialized unboxed integer range for-loop: for (v in start...end)
	var OP_FOR_INT_PREP = 56;   // iregs[A] = start; iregs[A+1] = end; if (start >= end) pc += sBx
	var OP_FOR_INT_STEP = 57;   // var next = iregs[A] + 1; iregs[A] = next; if (next < iregs[A+1]) pc += sBx

	// General iterator / fast Array for-loop
	var OP_ITER_INIT = 58;
	var OP_ITER_NEXT = 59;
	var OP_ITER_NEXT_KV = 60;

	// Calls & Constructors
	var OP_CALL = 61;           // R[A] = call(null, R[B], R[B+1..B+C])
	var OP_CALL_METHOD = 62;    // 3-word: [A(dst), B(objReg), C(argc)] + [nameIdx | (safe << 30)] + [icSlot]
	var OP_NEW = 63;            // 2-word: [A(dst), B(argBase), C(argc)] + [classNameIdx]

	// Closures & Return
	var OP_CLOSURE = 64;        // R[A] = makeClosure(protos[Bx])
	var OP_RETURN = 65;         // return R[A]
	var OP_RETURN_NULL = 66;    // return null

	// Collections & Objects
	var OP_NEW_ARRAY = 67;      // R[A] = [R[B] .. R[B+C-1]]
	var OP_NEW_OBJECT = 68;     // R[A] = {}
	var OP_SET_OBJ_FIELD = 69;  // 2-word: [A(obj), B(val), 0] + [nameIdx]
	var OP_NEW_MAP = 70;        // 2-word: [A(dst), B(base), C(count)] + [keyHint: 0=auto, 1=String, 2=Int, 3=Enum, 4=Object]

	// Exceptions, Cast, Meta, Switch, Fallback
	var OP_THROW = 71;          // throw R[A]
	var OP_CAST = 72;           // R[A] = castCustomClass(R[B])
	var OP_SET_BYPASS = 73;     // interp.isBypassAccessor = (A != 0)
	var OP_MATCH_ENUM = 74;     // 2-word: [A(valReg), B(dstBase), C(argc)] + [ctorNameIdx]
	var OP_EXEC_AST = 75;       // R[A] = interp.expr(proto.exprs[Bx])
	var OP_GET_FIELD_PATH = 76; // 3-word: [A(dst), B(objReg), C(flag)] + [fieldNameIdx] + [fullPathNameIdx]

	// Packing helpers
	public static inline var MAX_SBX:Int = 32767;
	public static inline var BIAS_SBX:Int = 32768;

	public static inline function abc(op:OpCode, a:Int, b:Int, c:Int):Int {
		return (op : Int) | ((a & 0xFF) << 8) | ((b & 0xFF) << 16) | ((c & 0xFF) << 24);
	}

	public static inline function abx(op:OpCode, a:Int, bx:Int):Int {
		return (op : Int) | ((a & 0xFF) << 8) | ((bx & 0xFFFF) << 16);
	}

	public static inline function asbx(op:OpCode, a:Int, sbx:Int):Int {
		return (op : Int) | ((a & 0xFF) << 8) | (((sbx + BIAS_SBX) & 0xFFFF) << 16);
	}

	public static inline function getOp(ins:Int):OpCode return cast (ins & 0xFF);
	public static inline function getA(ins:Int):Int return (ins >>> 8) & 0xFF;
	public static inline function getB(ins:Int):Int return (ins >>> 16) & 0xFF;
	public static inline function getC(ins:Int):Int return (ins >>> 24) & 0xFF;
	public static inline function getBx(ins:Int):Int return (ins >>> 16) & 0xFFFF;
	public static inline function getSBx(ins:Int):Int return ((ins >>> 16) & 0xFFFF) - BIAS_SBX;
}
