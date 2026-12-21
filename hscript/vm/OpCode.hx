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
	var OP_LOAD_INT = 5;        // R[A] = sBx (small signed 16-bit int)
	var OP_LOAD_K = 6;          // R[A] = consts[Bx]

	// Upvalues (captured locals)
	var OP_NEW_CELL = 7;        // R[A] = new UpvalueCell(R[B])  (if B == 255 -> null)
	var OP_GET_CELL = 8;        // R[A] = (R[B]:UpvalueCell).val
	var OP_SET_CELL = 9;        // (R[A]:UpvalueCell).val = R[B]
	var OP_GET_UPVAL = 10;      // R[A] = upvals[B].val
	var OP_SET_UPVAL = 11;      // upvals[A].val = R[B]

	// Globals / ScriptObject / Static / CustomClass variables
	var OP_GET_GLOBAL = 12;     // R[A] = resolve(names[Bx], doException=true)
	var OP_GET_GLOBAL_OPT = 13; // R[A] = resolve(names[Bx], doException=false)
	var OP_SET_GLOBAL = 14;     // assignGlobal(names[Bx], R[A])  (R[A] updated with result)
	var OP_DEF_GLOBAL = 15;     // define top-level var names[Bx] = R[A] (flags in next word)

	// Fields
	var OP_GET_FIELD = 16;      // R[A] = get(R[B], names[C]) (or next word if wide; actually use ABx + extra or ABC with names)
	var OP_GET_FIELD_SAFE = 17; // R[A] = R[B] == null ? null : get(R[B], names[C])
	var OP_SET_FIELD = 18;      // set(R[A], names[B], R[C])
	var OP_SET_FIELD_SAFE = 19; // if (R[A] != null) set(R[A], names[B], R[C])
	var OP_GET_FIELD_K = 20;    // 2-word: [A, B, flags] + [nameIdx] (supports >255 field names)
	var OP_SET_FIELD_K = 21;    // 2-word: [A(obj), C(val), safe] + [nameIdx]
	var OP_GET_TYPE_PATH = 22;  // R[A] = resolveTypePath(names[Bx]) (fallback for flixel.FlxG etc.)

	// Indexing (Array / Map)
	var OP_GET_INDEX = 23;      // R[A] = indexGet(R[B], R[C])
	var OP_SET_INDEX = 24;      // indexSet(R[A], R[B], R[C])

	// Binary ops (R[A] = R[B] op R[C])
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
	var OP_IS_PRIM = 43;        // R[A] = checkIsPrim(R[B], C: 0=Int,1=Float,2=Bool,3=String,4=Dynamic,5=Class,6=IMap)
	var OP_NEW_INT_ITER = 44;   // R[A] = new IntIterator(R[B], R[C])

	// Specialized fast integer ops
	var OP_ADD_INT_K = 45;      // R[A] = R[A] + sBx  (fast i += 1, i++, i--)

	// Unary ops
	var OP_NOT = 46;            // R[A] = (R[B] != true)
	var OP_NEG = 47;            // R[A] = -R[B]
	var OP_BNOT = 48;           // R[A] = ~R[B]
	var OP_TO_BOOL = 49;        // R[A] = (R[B] == true)

	// Control flow
	var OP_JMP = 50;            // pc += sBx
	var OP_JMP_FALSE = 51;      // if (R[A] != true) pc += sBx
	var OP_JMP_TRUE = 52;       // if (R[A] == true) pc += sBx
	var OP_JMP_NULL = 53;       // if (R[A] == null) pc += sBx
	var OP_JMP_NOT_NULL = 54;   // if (R[A] != null) pc += sBx
	var OP_JMP_WIDE = 55;       // 2-word: pc += nextWord (signed 32-bit)

	// Specialized integer range for-loop: for (v in start...end)
	// R[A] = idx (int), R[A+1] = end (int)
	var OP_FOR_INT_PREP = 56;   // R[A] = (R[A]:Int); R[A+1] = (R[A+1]:Int); if (R[A] >= R[A+1]) pc += sBx
	var OP_FOR_INT_STEP = 57;   // var next = (R[A]:Int) + 1; R[A] = next; if (next < (R[A+1]:Int)) pc += sBx

	// General iterator / fast Array for-loop
	// R[A] = iterState (Array or Iterator), R[A+1] = index/flag (-1 for generic Iterator, >=0 for Array)
	var OP_ITER_INIT = 58;      // init iterator from R[A]; B = allowKeyValue (0/1)
	var OP_ITER_NEXT = 59;      // step iterator at R[A], store val in R[A+2] (if kv: key in R[A+2], val in R[A+3]); if done pc += sBx
	var OP_ITER_NEXT_KV = 60;   // key-value version

	// Calls & Constructors
	// Args are placed in contiguous registers R[B+1 .. B+C]
	var OP_CALL = 61;           // R[A] = call(null, R[B], R[B+1..B+C])
	var OP_CALL_METHOD = 62;    // 2-word: [A(dst), B(objReg), C(argc)] + [nameIdx | (safe << 31)]
	var OP_NEW = 63;            // 2-word: [A(dst), B(argBase), C(argc)] + [classNameIdx]

	// Closures & Return
	var OP_CLOSURE = 64;        // R[A] = makeClosure(protos[Bx])
	var OP_RETURN = 65;         // return R[A]
	var OP_RETURN_NULL = 66;    // return null

	// Collections & Objects
	var OP_NEW_ARRAY = 67;      // R[A] = [R[B] .. R[B+C-1]]
	var OP_NEW_OBJECT = 68;     // R[A] = {}
	var OP_SET_OBJ_FIELD = 69;  // 2-word: [A(obj), B(val), 0] + [nameIdx]  (UnsafeReflect.setField)
	var OP_NEW_MAP = 70;        // R[A] = buildMap(R[B .. B+2*C-1]) (C pairs of key,val)

	// Exceptions, Cast, Meta, Switch, Fallback
	var OP_THROW = 71;          // throw R[A]
	var OP_CAST = 72;           // R[A] = castCustomClass(R[B])
	var OP_SET_BYPASS = 73;     // interp.isBypassAccessor = (A != 0)
	var OP_MATCH_ENUM = 74;     // 2-word: [A(valReg), B(dstBase), C(argc)] + [ctorNameIdx] -> sets R[A+...], jumps if no match? Uses sBx in next word
	var OP_EXEC_AST = 75;       // R[A] = interp.expr(proto.exprs[Bx])

	// Fast field get with package-path fallback (for non-local ident chains like flixel.FlxG)
	var OP_GET_FIELD_PATH = 76; // 2-word: [A(dst), B(objReg), C(safe)] + [fieldNameIdx] + [fullPathNameIdx] (3-word)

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
