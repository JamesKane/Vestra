import CLLVM
import VestraCore

// The arithmetic helpers that LLVM may call where a program has 128-bit
// division or conversions, or a float remainder (SPEC §13). The toolchain's
// implementation of each is linked weakly and hidden, as `memcpy` and the
// others are.

public enum RuntimeSymbols {
    static let memory = ["memcpy", "memmove", "memset", "memcmp"]
    static let integers = ["__divti3", "__modti3", "__udivti3", "__umodti3"]
    static let floats = [
        "__fixdfti", "__fixsfti", "__fixunsdfti", "__fixunssfti",
        "__floattidf", "__floattisf", "__floatuntidf", "__floatuntisf", "fmod", "fmodf",
    ]

    static let fused = ["fma", "fmaf"]

    /// What the compiler may call in a program for `target` without the program
    /// naming it, or `nil` for a target that it does not build for.
    public static func list(for target: TargetConfig, noFloat: Bool) -> [String]? {
        guard ["aarch64", "x86_64", "riscv64"].contains(target.archName), target.osName != "windows" else { return nil }
        let probe = target.isUEFI && target.archName == "x86_64" ? ["__chkstk"] : []
        if noFloat { return memory + integers + probe }
        // The baseline `x86_64` has no instruction for `mulAdd` (§11).
        return memory + integers + floats + (target.archName == "x86_64" ? fused : []) + probe
    }
}

extension CodeGenerator {
    /// Links the helpers into the module; a definition the program has of one
    /// stays.
    func defineArithmeticHelpers() throws {
        var text = Self.integerHelpers
        if !noFloat { text += Self.floatHelpers }
        if !noFloat && target.archName == "x86_64" { text += Self.fusedHelpers }
        if target.isUEFI && target.archName == "x86_64" { text += Self.stackProbe }
        let buffer = text.withCString {
            LLVMCreateMemoryBufferWithMemoryRangeCopy($0, text.utf8.count, "runtime")
        }
        var made: LLVMModuleRef? = nil
        var message: UnsafeMutablePointer<CChar>? = nil
        // The parser takes the buffer.
        if LLVMParseIRInContext(context, buffer, &made, &message) != 0 {
            let said = message.map { String(cString: $0) } ?? "?"
            if let message { LLVMDisposeMessage(message) }
            throw LLVMBackendError.emissionFailed("the runtime helpers do not parse: \(said)")
        }
        var function = LLVMGetFirstFunction(made)
        while let one = function {
            if LLVMCountBasicBlocks(one) > 0 && noFloat { attribute(one, functionIndex, "noimplicitfloat") }
            if LLVMCountBasicBlocks(one) > 0 && redZoneForbidden { attribute(one, functionIndex, "noredzone") }
            if LLVMCountBasicBlocks(one) > 0 && !targetFeatures.isEmpty {
                attribute(one, functionIndex, "target-features", targetFeatures)
            }
            function = LLVMGetNextFunction(one)
        }
        LLVMSetTarget(made, target.triple)
        LLVMSetTarget(module.module, target.triple)
        if LLVMLinkModules2(module.module, made) != 0 {
            throw LLVMBackendError.emissionFailed("the runtime helpers do not link")
        }
    }

    /// Touches each page of a frame of `rax` bytes, top down, and changes no
    /// register but the flags (§13).
    private static let stackProbe = #"""
        define weak void @__chkstk() naked nounwind {
          call void asm sideeffect "pushq %rcx\0Apushq %rax\0Aleaq 24(%rsp), %rcx\0A1:\0Acmpq $$4096, %rax\0Ajbe 2f\0Asubq $$4096, %rcx\0Atestq %rcx, (%rcx)\0Asubq $$4096, %rax\0Ajmp 1b\0A2:\0Asubq %rax, %rcx\0Atestq %rcx, (%rcx)\0Apopq %rax\0Apopq %rcx\0Aretq", ""()
          unreachable
        }

    """#

    /// One bit of the quotient at a time: nothing here is itself a call of a
    /// helper. The divisor is not zero, which is checked before (§4.1).
    private static let integerHelpers = """
        define internal i128 @__vestra_udivmod(i128 %n, i128 %d, i1 %remainder) nounwind "no-builtins" {
        entry:
          br label %round
        round:
          %i = phi i32 [ 0, %entry ], [ %next, %round ]
          %q = phi i128 [ %n, %entry ], [ %quotient, %round ]
          %r = phi i128 [ 0, %entry ], [ %rest, %round ]
          %carry = icmp slt i128 %r, 0
          %high = lshr i128 %q, 127
          %twice = shl i128 %r, 1
          %taken = or i128 %twice, %high
          %above = icmp uge i128 %taken, %d
          %goes = or i1 %carry, %above
          %less = sub i128 %taken, %d
          %rest = select i1 %goes, i128 %less, i128 %taken
          %moved = shl i128 %q, 1
          %bit = zext i1 %goes to i128
          %quotient = or i128 %moved, %bit
          %next = add i32 %i, 1
          %done = icmp eq i32 %next, 128
          br i1 %done, label %out, label %round
        out:
          %result = select i1 %remainder, i128 %rest, i128 %quotient
          ret i128 %result
        }
        define weak hidden i128 @__udivti3(i128 %n, i128 %d) nounwind {
          %v = call i128 @__vestra_udivmod(i128 %n, i128 %d, i1 false)
          ret i128 %v
        }
        define weak hidden i128 @__umodti3(i128 %n, i128 %d) nounwind {
          %v = call i128 @__vestra_udivmod(i128 %n, i128 %d, i1 true)
          ret i128 %v
        }
        define weak hidden i128 @__divti3(i128 %n, i128 %d) nounwind {
          %ns = ashr i128 %n, 127
          %ds = ashr i128 %d, 127
          %nx = xor i128 %n, %ns
          %na = sub i128 %nx, %ns
          %dx = xor i128 %d, %ds
          %da = sub i128 %dx, %ds
          %v = call i128 @__vestra_udivmod(i128 %na, i128 %da, i1 false)
          %s = xor i128 %ns, %ds
          %x = xor i128 %v, %s
          %r = sub i128 %x, %s
          ret i128 %r
        }
        define weak hidden i128 @__modti3(i128 %n, i128 %d) nounwind {
          %ns = ashr i128 %n, 127
          %ds = ashr i128 %d, 127
          %nx = xor i128 %n, %ns
          %na = sub i128 %nx, %ns
          %dx = xor i128 %d, %ds
          %da = sub i128 %dx, %ds
          %v = call i128 @__vestra_udivmod(i128 %na, i128 %da, i1 true)
          %x = xor i128 %v, %ns
          %r = sub i128 %x, %ns
          ret i128 %r
        }

        """

    private static let floatHelpers: String = {
        var text = ""
        // Conversions to 128 bits are truncation toward zero; what does not fit
        // is clamped, and the compiler has checked or discards it.
        for (name, type, wide, mantissa, bias) in [("df", "double", 64, 52, 1023), ("sf", "float", 32, 23, 127)] {
            let ones = (1 << (wide - 1 - mantissa)) - 1
            let low = (1 << mantissa) - 1
            let hidden = 1 << mantissa
            let parts = """
                  %b = bitcast \(type) %x to i\(wide)
                  %shifted = lshr i\(wide) %b, \(mantissa)
                  %field = and i\(wide) %shifted, \(ones)
                  %e = sub i\(wide) %field, \(bias)
                  %small = icmp slt i\(wide) %e, 0
                  %kept = and i\(wide) %b, \(low)
                  %m = or i\(wide) %kept, \(hidden)
                  %wm = zext i\(wide) %m to i128
                  %we = sext i\(wide) %e to i128
                  %down = icmp sle i\(wide) %e, \(mantissa)
                  %by = sub i128 \(mantissa), %we
                  %up = sub i128 %we, \(mantissa)
                  %right = lshr i128 %wm, %by
                  %left = shl i128 %wm, %up
                  %size = select i1 %down, i128 %right, i128 %left
                  %negative = icmp slt i\(wide) %b, 0
                """
            text += """
                define weak hidden i128 @__fixuns\(name)ti(\(type) %x) nounwind {
                \(parts)
                  %huge = icmp sge i\(wide) %e, 128
                  %most = select i1 %huge, i128 -1, i128 %size
                  %none = or i1 %small, %negative
                  %r = select i1 %none, i128 0, i128 %most
                  ret i128 %r
                }
                define weak hidden i128 @__fix\(name)ti(\(type) %x) nounwind {
                \(parts)
                  %minus = sub i128 0, %size
                  %signed = select i1 %negative, i128 %minus, i128 %size
                  %huge = icmp sge i\(wide) %e, 127
                  %end = select i1 %negative, i128 -170141183460469231731687303715884105728, i128 170141183460469231731687303715884105727
                  %most = select i1 %huge, i128 %end, i128 %signed
                  %r = select i1 %small, i128 0, i128 %most
                  ret i128 %r
                }

                """
            // The value is cut to 64 bits, with a last bit that says whether
            // anything was lost, so that the one rounding is the right one.
            text += """
                define weak hidden \(type) @__floatunti\(name)(i128 %x) nounwind {
                entry:
                  %top = lshr i128 %x, 64
                  %high = trunc i128 %top to i64
                  %low = trunc i128 %x to i64
                  %fits = icmp eq i64 %high, 0
                  br i1 %fits, label %short, label %long
                short:
                  %a = uitofp i64 %low to \(type)
                  ret \(type) %a
                long:
                  %zeros = call i64 @llvm.ctlz.i64(i64 %high, i1 true)
                  %by = sub i64 64, %zeros
                  %wide = zext i64 %by to i128
                  %cut = lshr i128 %x, %wide
                  %back = shl i128 %cut, %wide
                  %lost = icmp ne i128 %back, %x
                  %sticky = zext i1 %lost to i64
                  %kept = trunc i128 %cut to i64
                  %m = or i64 %kept, %sticky
                  %f = uitofp i64 %m to \(type)
                  %biased = add i64 %by, \(bias)
                  %placed = shl i64 %biased, \(mantissa)
                  %bits = \(wide == 64 ? "add i64 %placed, 0" : "trunc i64 %placed to i32")
                  %scale = bitcast i\(wide) %bits to \(type)
                  %r = fmul \(type) %f, %scale
                  ret \(type) %r
                }
                define weak hidden \(type) @__floatti\(name)(i128 %x) nounwind {
                  %s = ashr i128 %x, 127
                  %o = xor i128 %x, %s
                  %a = sub i128 %o, %s
                  %v = call \(type) @__floatunti\(name)(i128 %a)
                  %n = fneg \(type) %v
                  %negative = icmp slt i128 %x, 0
                  %r = select i1 %negative, \(type) %n, \(type) %v
                  ret \(type) %r
                }

                """
        }
        // Exact: one subtraction of the divisor's significand for each power of
        // two between the two exponents. A `Float32` remainder is exact in
        // `Float64` and is one of its values.
        text += """
            declare i64 @llvm.ctlz.i64(i64, i1)
            define internal double @__vestra_fmod(double %x, double %y) nounwind "no-builtins" {
            entry:
              %ux = bitcast double %x to i64
              %uy = bitcast double %y to i64
              %ax = and i64 %ux, 9223372036854775807
              %ay = and i64 %uy, 9223372036854775807
              %sign = and i64 %ux, -9223372036854775808
              %yzero = icmp eq i64 %ay, 0
              %ynan = icmp ugt i64 %ay, 9218868437227405312
              %xinf = icmp uge i64 %ax, 9218868437227405312
              %b1 = or i1 %yzero, %ynan
              %bad = or i1 %b1, %xinf
              br i1 %bad, label %invalid, label %valid
            invalid:
              %p = fmul double %x, %y
              %q = fdiv double %p, %p
              ret double %q
            valid:
              %under = icmp ult i64 %ax, %ay
              br i1 %under, label %itself, label %compare
            itself:
              ret double %x
            compare:
              %same = icmp eq i64 %ax, %ay
              br i1 %same, label %zero, label %normal
            zero:
              %z = bitcast i64 %sign to double
              ret double %z
            normal:
              %fx = lshr i64 %ax, 52
              %fy = lshr i64 %ay, 52
              %zx = call i64 @llvm.ctlz.i64(i64 %ax, i1 false)
              %zy = call i64 @llvm.ctlz.i64(i64 %ay, i1 false)
              %subx = icmp eq i64 %fx, 0
              %suby = icmp eq i64 %fy, 0
              %lx = sub i64 %zx, 11
              %ly = sub i64 %zy, 11
              %sx = shl i64 %ax, %lx
              %sy = shl i64 %ay, %ly
              %ex0 = sub i64 1, %lx
              %ey0 = sub i64 1, %ly
              %cutx = and i64 %ax, 4503599627370495
              %cuty = and i64 %ay, 4503599627370495
              %nx = or i64 %cutx, 4503599627370496
              %ny = or i64 %cuty, 4503599627370496
              %mx = select i1 %subx, i64 %sx, i64 %nx
              %my = select i1 %suby, i64 %sy, i64 %ny
              %ex = select i1 %subx, i64 %ex0, i64 %fx
              %ey = select i1 %suby, i64 %ey0, i64 %fy
              br label %reduce
            reduce:
              %m = phi i64 [ %mx, %normal ], [ %doubled, %step ]
              %e = phi i64 [ %ex, %normal ], [ %e1, %step ]
              %d = sub i64 %m, %my
              %fits = icmp sge i64 %d, 0
              %left = select i1 %fits, i64 %d, i64 %m
              %none = icmp eq i64 %left, 0
              br i1 %none, label %zero, label %more
            more:
              %again = icmp sgt i64 %e, %ey
              br i1 %again, label %step, label %finish
            step:
              %doubled = shl i64 %left, 1
              %e1 = sub i64 %e, 1
              br label %reduce
            finish:
              %lead = call i64 @llvm.ctlz.i64(i64 %left, i1 true)
              %by = sub i64 %lead, 11
              %high = shl i64 %left, %by
              %last = sub i64 %e, %by
              %positive = icmp sgt i64 %last, 0
              br i1 %positive, label %whole, label %tiny
            whole:
              %trimmed = sub i64 %high, 4503599627370496
              %placed = shl i64 %last, 52
              %w = or i64 %trimmed, %placed
              br label %done
            tiny:
              %drop = sub i64 1, %last
              %t = lshr i64 %high, %drop
              br label %done
            done:
              %value = phi i64 [ %w, %whole ], [ %t, %tiny ]
              %signed = or i64 %value, %sign
              %r = bitcast i64 %signed to double
              ret double %r
            }
            define weak hidden double @fmod(double %x, double %y) nounwind {
              %r = call double @__vestra_fmod(double %x, double %y)
              ret double %r
            }
            define weak hidden float @fmodf(float %x, float %y) nounwind {
              %wx = fpext float %x to double
              %wy = fpext float %y to double
              %w = call double @__vestra_fmod(double %wx, double %wy)
              %r = fptrunc double %w to float
              ret float %r
            }

            """
        return text
    }()

    /// `a * b + c` with one rounding. For `Float64` it is worked out in 128
    /// bits: the product is exact, and what is shifted out of the smaller of
    /// the two leaves a last bit set. For `Float32` the product is exact in
    /// `Float64`, and the sum is rounded to odd there before it is cut.
    private static let fusedHelpers = """
        declare i128 @llvm.ctlz.i128(i128, i1)
        define weak hidden double @fma(double %a, double %b, double %c) nounwind "no-builtins" {
        entry:
          %ua = bitcast double %a to i64
          %ub = bitcast double %b to i64
          %uc = bitcast double %c to i64
          %aa = and i64 %ua, 9223372036854775807
          %ab = and i64 %ub, 9223372036854775807
          %ac = and i64 %uc, 9223372036854775807
          %ainf = icmp uge i64 %aa, 9218868437227405312
          %binf = icmp uge i64 %ab, 9218868437227405312
          %cinf = icmp uge i64 %ac, 9218868437227405312
          %azero = icmp eq i64 %aa, 0
          %bzero = icmp eq i64 %ab, 0
          %czero = icmp eq i64 %ac, 0
          %p1 = or i1 %ainf, %binf
          %p2 = or i1 %azero, %bzero
          %plain = or i1 %p1, %p2
          br i1 %plain, label %unfused, label %finite
        unfused:
          %product = fmul double %a, %b
          %sum = fadd double %product, %c
          ret double %sum
        finite:
          br i1 %cinf, label %other, label %nonzero
        other:
          %same = fadd double %c, %c
          ret double %same
        nonzero:
          br i1 %czero, label %only, label %exact
        only:
          %m = fmul double %a, %b
          ret double %m
        exact:
          %fa = lshr i64 %aa, 52
          %fb = lshr i64 %ab, 52
          %fc = lshr i64 %ac, 52
          %ta = and i64 %ua, 4503599627370495
          %tb = and i64 %ub, 4503599627370495
          %tc = and i64 %uc, 4503599627370495
          %sa = icmp eq i64 %fa, 0
          %sb = icmp eq i64 %fb, 0
          %sc = icmp eq i64 %fc, 0
          %ha = or i64 %ta, 4503599627370496
          %hb = or i64 %tb, 4503599627370496
          %hc = or i64 %tc, 4503599627370496
          %ma = select i1 %sa, i64 %ta, i64 %ha
          %mb = select i1 %sb, i64 %tb, i64 %hb
          %mc = select i1 %sc, i64 %tc, i64 %hc
          %ka = select i1 %sa, i64 1, i64 %fa
          %kb = select i1 %sb, i64 1, i64 %fb
          %kc = select i1 %sc, i64 1, i64 %fc
          %wa = zext i64 %ma to i128
          %wb = zext i64 %mb to i128
          %wc = zext i64 %mc to i128
          %p = mul i128 %wa, %wb
          %kab = add i64 %ka, %kb
          %pe = sub i64 %kab, 2150
          %ce = sub i64 %kc, 1075
          %pz = call i128 @llvm.ctlz.i128(i128 %p, i1 true)
          %cz = call i128 @llvm.ctlz.i128(i128 %wc, i1 true)
          %pby = sub i128 %pz, 2
          %cby = sub i128 %cz, 2
          %pn = shl i128 %p, %pby
          %cn = shl i128 %wc, %cby
          %pby64 = trunc i128 %pby to i64
          %cby64 = trunc i128 %cby to i64
          %pne = sub i64 %pe, %pby64
          %cne = sub i64 %ce, %cby64
          %uab = xor i64 %ua, %ub
          %psign = and i64 %uab, -9223372036854775808
          %csign = and i64 %uc, -9223372036854775808
          %higher = icmp sgt i64 %pne, %cne
          %level = icmp eq i64 %pne, %cne
          %more = icmp uge i128 %pn, %cn
          %tie = and i1 %level, %more
          %first = or i1 %higher, %tie
          %big = select i1 %first, i128 %pn, i128 %cn
          %little = select i1 %first, i128 %cn, i128 %pn
          %be = select i1 %first, i64 %pne, i64 %cne
          %le = select i1 %first, i64 %cne, i64 %pne
          %sign = select i1 %first, i64 %psign, i64 %csign
          %apart = sub i64 %be, %le
          %far = icmp uge i64 %apart, 127
          %by = select i1 %far, i64 127, i64 %apart
          %wby = zext i64 %by to i128
          %down = lshr i128 %little, %wby
          %back = shl i128 %down, %wby
          %lost = icmp ne i128 %back, %little
          %sticky = zext i1 %lost to i128
          %aligned = or i128 %down, %sticky
          %agree = icmp eq i64 %psign, %csign
          %added = add i128 %big, %aligned
          %taken = sub i128 %big, %aligned
          %r = select i1 %agree, i128 %added, i128 %taken
          %nothing = icmp eq i128 %r, 0
          br i1 %nothing, label %zero, label %round
        zero:
          ret double 0.0
        round:
          %rz = call i128 @llvm.ctlz.i128(i128 %r, i1 true)
          %n = shl i128 %r, %rz
          %rz64 = trunc i128 %rz to i64
          %ne = sub i64 %be, %rz64
          %top = add i64 %ne, 127
          %tiny = icmp slt i64 %top, -1022
          %under = sub i64 -1022, %top
          %deep = add i64 %under, 75
          %shift = select i1 %tiny, i64 %deep, i64 75
          %gone = icmp sgt i64 %shift, 128
          br i1 %gone, label %vanish, label %keep
        vanish:
          %v = bitcast i64 %sign to double
          ret double %v
        keep:
          %all = icmp eq i64 %shift, 128
          %cut = select i1 %all, i64 127, i64 %shift
          %wcut = zext i64 %cut to i128
          %shifted = lshr i128 %n, %wcut
          %q = select i1 %all, i128 0, i128 %shifted
          %kept = shl i128 %q, %wcut
          %rem = sub i128 %n, %kept
          %under1 = sub i64 %shift, 1
          %w1 = zext i64 %under1 to i128
          %half = shl i128 1, %w1
          %above = icmp ugt i128 %rem, %half
          %even = icmp eq i128 %rem, %half
          %odd = trunc i128 %q to i1
          %tied = and i1 %even, %odd
          %up = or i1 %above, %tied
          %one = zext i1 %up to i128
          %rounded = add i128 %q, %one
          %low = trunc i128 %rounded to i64
          %field = add i64 %top, 1022
          %placed = shl i64 %field, 52
          %normal = add i64 %placed, %low
          %bits = select i1 %tiny, i64 %low, i64 %normal
          %large = icmp sgt i64 %top, 1023
          %past = icmp uge i64 %bits, 9218868437227405312
          %over = or i1 %large, %past
          %held = select i1 %over, i64 9218868437227405312, i64 %bits
          %signed = or i64 %held, %sign
          %out = bitcast i64 %signed to double
          ret double %out
        }
        define weak hidden float @fmaf(float %a, float %b, float %c) nounwind "no-builtins" {
        entry:
          %wa = fpext float %a to double
          %wb = fpext float %b to double
          %wc = fpext float %c to double
          %p = fmul double %wa, %wb
          %s = fadd double %p, %wc
          %bs = bitcast double %s to i64
          %as = and i64 %bs, 9223372036854775807
          %special = icmp uge i64 %as, 9218868437227405312
          br i1 %special, label %done, label %error
        error:
          %v = fsub double %s, %p
          %u = fsub double %s, %v
          %e1 = fsub double %p, %u
          %e2 = fsub double %wc, %v
          %e = fadd double %e1, %e2
          %exact = fcmp oeq double %e, 0.0
          %low = and i64 %bs, 1
          %isodd = icmp ne i64 %low, 0
          %leave = or i1 %exact, %isodd
          br i1 %leave, label %done, label %nudge
        nudge:
          %epos = fcmp ogt double %e, 0.0
          %spos = icmp sge i64 %bs, 0
          %away = icmp eq i1 %epos, %spos
          %inc = add i64 %bs, 1
          %dec = sub i64 %bs, 1
          %odd = select i1 %away, i64 %inc, i64 %dec
          %od = bitcast i64 %odd to double
          br label %done
        done:
          %r = phi double [ %s, %entry ], [ %s, %error ], [ %od, %nudge ]
          %f = fptrunc double %r to float
          ret float %f
        }

        """
}
