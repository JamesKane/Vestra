/// What Vestra writes where a name from another language was not found. It is
/// added to the error, and looked up only then.
enum ForeignNames {
    static func hint(_ name: String) -> String {
        let say: String
        switch name {
        case "i8", "i16", "i32", "i64", "i128": say = "write `Int\(name.dropFirst())`"
        case "u8", "u16", "u32", "u64", "u128": say = "write `UInt\(name.dropFirst())`"
        case "f32", "float": say = "write `Float32`"
        case "f64", "double": say = "write `Float64`"
        case "usize": say = "write `UInt`"
        case "isize", "int": say = "write `Int`"
        case "uint": say = "write `UInt`"
        case "bool", "boolean": say = "write `Bool`"
        case "char": say = "a byte is `UInt8`"
        case "void": say = "write `Unit`, or leave the result type out"
        case "str", "string", "String": say = "a literal is a `StrConst`, and a borrowed view is a `Str`"
        case "None", "null", "NULL", "nullptr": say = "write `nil`"
        case "Some": say = "an optional takes the value itself: write `x`, not `Some(x)`"
        case "print", "println", "printf", "puts":
            say = "`import std.io` and call `io.print` (a package names `std = { toolchain = true }`); without an operating system, write to the device yourself"
        default: return ""
        }
        return ": \(say)"
    }
}
