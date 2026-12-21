package hscript.utils;

#if !hscriptNoWildcardImports
import haxe.ds.StringMap;
import hscript.macros.WildcardMacro;

class TypeListRegistry {
    static var list(default, null):StringMap<Array<String>>;
    public static function get(pkg:String) {
        if (list == null) list = WildcardMacro.getTypes();
        final map = list;
        return map != null ? map.get(pkg) : null;
    }
}
#end