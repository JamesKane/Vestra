import VestraCore
import VestraSyntax

/// Target-independent two's-complement integer value up to 128 bits (§10).
/// Stores the bit pattern masked to `bitWidth` (for unsigned) or sign-extended across 128 bits (for signed).
public struct TargetInt: Equatable, Hashable, Sendable, CustomStringConvertible {
    public let lo: UInt64
    public let hi: UInt64
    public let kind: PrimitiveKind
    public let bitWidth: Int
    public let isSigned: Bool

    public init(lo: UInt64, hi: UInt64, kind: PrimitiveKind, pointerBits: Int) {
        self.kind = kind
        self.bitWidth = Self.width(of: kind, pointerBits: pointerBits)
        self.isSigned = kind.isSignedInteger
        let (nLo, nHi) = Self.normalize(lo: lo, hi: hi, bitWidth: self.bitWidth, isSigned: self.isSigned)
        self.lo = nLo
        self.hi = nHi
    }

    public init(signed value: Int64, kind: PrimitiveKind, pointerBits: Int) {
        let lo = UInt64(bitPattern: value)
        let hi: UInt64 = value < 0 ? UInt64.max : 0
        self.init(lo: lo, hi: hi, kind: kind, pointerBits: pointerBits)
    }

    public init(unsigned value: UInt64, kind: PrimitiveKind, pointerBits: Int) {
        self.init(lo: value, hi: 0, kind: kind, pointerBits: pointerBits)
    }

    /// `countOnes`, `leadingZeros`, `trailingZeros` or `byteSwapped` (§4.1).
    public func bits(_ name: String, pointerBits: Int) -> TargetInt {
        // What is above the width holds the sign, and is no part of the value.
        let low = bitWidth >= 64 ? lo : lo & ((1 << UInt64(bitWidth)) - 1)
        let high = bitWidth >= 128 ? hi : 0
        if name == "byteSwapped" {
            let swapped: (lo: UInt64, hi: UInt64) = bitWidth >= 128
                ? (high.byteSwapped, low.byteSwapped) : (low.byteSwapped >> UInt64(64 - bitWidth), 0)
            return TargetInt(lo: swapped.lo, hi: swapped.hi, kind: kind, pointerBits: pointerBits)
        }
        let count: Int
        switch name {
        case "countOnes": count = low.nonzeroBitCount + high.nonzeroBitCount
        case "leadingZeros": count = high != 0 ? high.leadingZeroBitCount : bitWidth - (64 - low.leadingZeroBitCount)
        default: count = low != 0 ? low.trailingZeroBitCount : high != 0 ? 64 + high.trailingZeroBitCount : bitWidth
        }
        return TargetInt(signed: Int64(count), kind: .int, pointerBits: pointerBits)
    }

    public static func width(of kind: PrimitiveKind, pointerBits: Int) -> Int {
        switch kind {
        case .int8, .uint8: return 8
        case .int16, .uint16: return 16
        case .int32, .uint32: return 32
        case .int64, .uint64: return 64
        case .int128, .uint128: return 128
        case .int, .uint: return pointerBits
        default: return pointerBits
        }
    }

    public static func normalize(lo: UInt64, hi: UInt64, bitWidth: Int, isSigned: Bool) -> (UInt64, UInt64) {
        if bitWidth >= 128 {
            return (lo, hi)
        }
        if bitWidth == 64 {
            if isSigned && (lo & (1 << 63)) != 0 {
                return (lo, UInt64.max)
            }
            return (lo, 0)
        }
        let mask: UInt64 = (1 << UInt64(bitWidth)) - 1
        let masked = lo & mask
        if isSigned && (masked & (1 << UInt64(bitWidth - 1))) != 0 {
            return (masked | ~mask, UInt64.max)
        }
        return (masked, 0)
    }

    public var isNegative: Bool {
        isSigned && (hi & (1 << 63)) != 0
    }

    public var isZero: Bool {
        lo == 0 && hi == 0
    }

    public var asInt64: Int64? {
        if isSigned {
            if isNegative && hi == UInt64.max && (lo & (1 << 63)) != 0 {
                return Int64(bitPattern: lo)
            }
            if !isNegative && hi == 0 && (lo & (1 << 63)) == 0 {
                return Int64(bitPattern: lo)
            }
            return nil
        } else {
            guard hi == 0 && lo <= UInt64(Int64.max) else { return nil }
            return Int64(lo)
        }
    }

    public var asUInt64: UInt64? {
        guard !isNegative && hi == 0 else { return nil }
        return lo
    }

    public var asInt: Int? {
        asInt64.flatMap { Int(exactly: $0) }
    }

    public static func minValue(kind: PrimitiveKind, pointerBits: Int) -> TargetInt {
        let w = width(of: kind, pointerBits: pointerBits)
        if !kind.isSignedInteger {
            return TargetInt(lo: 0, hi: 0, kind: kind, pointerBits: pointerBits)
        }
        if w == 128 {
            return TargetInt(lo: 0, hi: 1 << 63, kind: kind, pointerBits: pointerBits)
        }
        let signBit: UInt64 = 1 << UInt64(w - 1)
        return TargetInt(lo: signBit, hi: UInt64.max, kind: kind, pointerBits: pointerBits)
    }

    public static func maxValue(kind: PrimitiveKind, pointerBits: Int) -> TargetInt {
        let w = width(of: kind, pointerBits: pointerBits)
        if !kind.isSignedInteger {
            if w == 128 { return TargetInt(lo: UInt64.max, hi: UInt64.max, kind: kind, pointerBits: pointerBits) }
            if w == 64 { return TargetInt(lo: UInt64.max, hi: 0, kind: kind, pointerBits: pointerBits) }
            return TargetInt(lo: (1 << UInt64(w)) - 1, hi: 0, kind: kind, pointerBits: pointerBits)
        }
        if w == 128 {
            return TargetInt(lo: UInt64.max, hi: (1 << 63) - 1, kind: kind, pointerBits: pointerBits)
        }
        return TargetInt(lo: (1 << UInt64(w - 1)) - 1, hi: 0, kind: kind, pointerBits: pointerBits)
    }

    // MARK: - 128-bit Raw Helpers

    private static func add128(_ aLo: UInt64, _ aHi: UInt64, _ bLo: UInt64, _ bHi: UInt64) -> (UInt64, UInt64, Bool) {
        let (lo, c1) = aLo.addingReportingOverflow(bLo)
        let (hi1, c2) = aHi.addingReportingOverflow(bHi)
        let (hi, c3) = hi1.addingReportingOverflow(c1 ? 1 : 0)
        return (lo, hi, c2 || c3)
    }

    private static func sub128(_ aLo: UInt64, _ aHi: UInt64, _ bLo: UInt64, _ bHi: UInt64) -> (UInt64, UInt64, Bool) {
        let (lo, b1) = aLo.subtractingReportingOverflow(bLo)
        let (hi1, b2) = aHi.subtractingReportingOverflow(bHi)
        let (hi, b3) = hi1.subtractingReportingOverflow(b1 ? 1 : 0)
        return (lo, hi, b2 || b3)
    }

    private static func neg128(_ lo: UInt64, _ hi: UInt64) -> (UInt64, UInt64) {
        let (rLo, rHi, _) = add128(~lo, ~hi, 1, 0)
        return (rLo, rHi)
    }

    private static func mul128Unsigned(_ aLo: UInt64, _ aHi: UInt64, _ bLo: UInt64, _ bHi: UInt64) -> (lo: UInt64, hi: UInt64, overflow: Bool) {
        let (pHi, pLo) = aLo.multipliedFullWidth(by: bLo)
        let (c1, o1) = aLo.multipliedReportingOverflow(by: bHi)
        let (c2, o2) = aHi.multipliedReportingOverflow(by: bLo)
        let (hi1, o3) = pHi.addingReportingOverflow(c1)
        let (hi, o4) = hi1.addingReportingOverflow(c2)
        let highProdNonZero = (aHi != 0 && bHi != 0)
        return (pLo, hi, o1 || o2 || o3 || o4 || highProdNonZero)
    }

    private static func cmp128Unsigned(_ aLo: UInt64, _ aHi: UInt64, _ bLo: UInt64, _ bHi: UInt64) -> Int {
        if aHi != bHi { return aHi < bHi ? -1 : 1 }
        if aLo != bLo { return aLo < bLo ? -1 : 1 }
        return 0
    }

    private static func divRem128Unsigned(_ nLo: UInt64, _ nHi: UInt64, _ dLo: UInt64, _ dHi: UInt64) -> (qLo: UInt64, qHi: UInt64, rLo: UInt64, rHi: UInt64) {
        if nHi == 0 && dHi == 0 {
            return (nLo / dLo, 0, nLo % dLo, 0)
        }
        var qLo: UInt64 = 0
        var qHi: UInt64 = 0
        var rLo: UInt64 = 0
        var rHi: UInt64 = 0
        for bit in stride(from: 127, through: 0, by: -1) {
            rHi = (rHi << 1) | (rLo >> 63)
            rLo = rLo << 1
            let nBit: UInt64 = bit >= 64 ? ((nHi >> UInt64(bit - 64)) & 1) : ((nLo >> UInt64(bit)) & 1)
            rLo |= nBit
            if cmp128Unsigned(rLo, rHi, dLo, dHi) >= 0 {
                let (nrLo, nrHi, _) = sub128(rLo, rHi, dLo, dHi)
                rLo = nrLo
                rHi = nrHi
                if bit >= 64 {
                    qHi |= (1 << UInt64(bit - 64))
                } else {
                    qLo |= (1 << UInt64(bit))
                }
            }
        }
        return (qLo, qHi, rLo, rHi)
    }

    // MARK: - Arithmetic Operations

    private func fitsInTarget(lo rLo: UInt64, hi rHi: UInt64) -> Bool {
        let (nLo, nHi) = Self.normalize(lo: rLo, hi: rHi, bitWidth: bitWidth, isSigned: isSigned)
        return nLo == rLo && nHi == rHi
    }

    public func adding(_ rhs: TargetInt, wrapping: Bool, pointerBits: Int) -> TargetInt? {
        let (rLo, rHi, carry) = Self.add128(lo, hi, rhs.lo, rhs.hi)
        if wrapping {
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        }
        if isSigned {
            if bitWidth == 128 {
                let aNeg = (hi & (1 << 63)) != 0
                let bNeg = (rhs.hi & (1 << 63)) != 0
                let rNeg = (rHi & (1 << 63)) != 0
                if aNeg == bNeg && rNeg != aNeg { return nil }
                return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
            }
            if !fitsInTarget(lo: rLo, hi: rHi) { return nil }
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        } else {
            if carry || !fitsInTarget(lo: rLo, hi: rHi) { return nil }
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        }
    }

    public func subtracting(_ rhs: TargetInt, wrapping: Bool, pointerBits: Int) -> TargetInt? {
        let (rLo, rHi, borrow) = Self.sub128(lo, hi, rhs.lo, rhs.hi)
        if wrapping {
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        }
        if isSigned {
            if bitWidth == 128 {
                let aNeg = (hi & (1 << 63)) != 0
                let bNeg = (rhs.hi & (1 << 63)) != 0
                let rNeg = (rHi & (1 << 63)) != 0
                if aNeg != bNeg && rNeg != aNeg { return nil }
                return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
            }
            if !fitsInTarget(lo: rLo, hi: rHi) { return nil }
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        } else {
            if borrow || !fitsInTarget(lo: rLo, hi: rHi) { return nil }
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        }
    }

    public func multiplying(_ rhs: TargetInt, wrapping: Bool, pointerBits: Int) -> TargetInt? {
        if isSigned {
            let negA = isNegative
            let negB = rhs.isNegative
            let (absALo, absAHi) = negA ? Self.neg128(lo, hi) : (lo, hi)
            let (absBLo, absBHi) = negB ? Self.neg128(rhs.lo, rhs.hi) : (rhs.lo, rhs.hi)
            let (pLo, pHi, ovf) = Self.mul128Unsigned(absALo, absAHi, absBLo, absBHi)
            let negRes = negA != negB
            let (rLo, rHi) = negRes ? Self.neg128(pLo, pHi) : (pLo, pHi)
            if wrapping {
                return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
            }
            if ovf { return nil }
            if bitWidth == 128 {
                if !negRes && (rHi & (1 << 63)) != 0 { return nil }
                if negRes && !(rLo == 0 && rHi == 0) && (rHi & (1 << 63)) == 0 { return nil }
                return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
            }
            if !fitsInTarget(lo: rLo, hi: rHi) { return nil }
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        } else {
            let (pLo, pHi, ovf) = Self.mul128Unsigned(lo, hi, rhs.lo, rhs.hi)
            if wrapping {
                return TargetInt(lo: pLo, hi: pHi, kind: kind, pointerBits: pointerBits)
            }
            if ovf || !fitsInTarget(lo: pLo, hi: pHi) { return nil }
            return TargetInt(lo: pLo, hi: pHi, kind: kind, pointerBits: pointerBits)
        }
    }

    public func negated(pointerBits: Int) -> TargetInt? {
        guard isSigned else { return nil }
        let minV = Self.minValue(kind: kind, pointerBits: pointerBits)
        if self == minV { return nil }
        let (rLo, rHi) = Self.neg128(lo, hi)
        return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
    }

    public func divided(by rhs: TargetInt, pointerBits: Int) -> TargetInt? {
        if rhs.isZero { return nil }
        if isSigned {
            let minV = Self.minValue(kind: kind, pointerBits: pointerBits)
            if self == minV && rhs.asInt64 == -1 { return nil }
            let negA = isNegative
            let negB = rhs.isNegative
            let (absALo, absAHi) = negA ? Self.neg128(lo, hi) : (lo, hi)
            let (absBLo, absBHi) = negB ? Self.neg128(rhs.lo, rhs.hi) : (rhs.lo, rhs.hi)
            let (qLo, qHi, _, _) = Self.divRem128Unsigned(absALo, absAHi, absBLo, absBHi)
            let (rLo, rHi) = (negA != negB) ? Self.neg128(qLo, qHi) : (qLo, qHi)
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        } else {
            let (qLo, qHi, _, _) = Self.divRem128Unsigned(lo, hi, rhs.lo, rhs.hi)
            return TargetInt(lo: qLo, hi: qHi, kind: kind, pointerBits: pointerBits)
        }
    }

    public func remainder(dividingBy rhs: TargetInt, pointerBits: Int) -> TargetInt? {
        if rhs.isZero { return nil }
        if isSigned {
            let minV = Self.minValue(kind: kind, pointerBits: pointerBits)
            if self == minV && rhs.asInt64 == -1 { return nil }
            let negA = isNegative
            let negB = rhs.isNegative
            let (absALo, absAHi) = negA ? Self.neg128(lo, hi) : (lo, hi)
            let (absBLo, absBHi) = negB ? Self.neg128(rhs.lo, rhs.hi) : (rhs.lo, rhs.hi)
            let (_, _, remLo, remHi) = Self.divRem128Unsigned(absALo, absAHi, absBLo, absBHi)
            let (rLo, rHi) = negA ? Self.neg128(remLo, remHi) : (remLo, remHi)
            return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
        } else {
            let (_, _, remLo, remHi) = Self.divRem128Unsigned(lo, hi, rhs.lo, rhs.hi)
            return TargetInt(lo: remLo, hi: remHi, kind: kind, pointerBits: pointerBits)
        }
    }

    public func shiftedLeft(by rhs: TargetInt, pointerBits: Int) -> TargetInt? {
        guard let shift = rhs.asInt, shift >= 0, shift < bitWidth else { return nil }
        if shift == 0 { return self }
        let rLo: UInt64
        let rHi: UInt64
        if shift >= 64 {
            rLo = 0
            rHi = lo << UInt64(shift - 64)
        } else {
            rLo = lo << UInt64(shift)
            rHi = (hi << UInt64(shift)) | (lo >> UInt64(64 - shift))
        }
        return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
    }

    public func shiftedRight(by rhs: TargetInt, pointerBits: Int) -> TargetInt? {
        guard let shift = rhs.asInt, shift >= 0, shift < bitWidth else { return nil }
        if shift == 0 { return self }
        let rLo: UInt64
        let rHi: UInt64
        if isSigned {
            if shift >= 64 {
                rLo = UInt64(bitPattern: Int64(bitPattern: hi) >> Int64(shift - 64))
                rHi = isNegative ? UInt64.max : 0
            } else {
                rLo = (lo >> UInt64(shift)) | (hi << UInt64(64 - shift))
                rHi = UInt64(bitPattern: Int64(bitPattern: hi) >> Int64(shift))
            }
        } else {
            if shift >= 64 {
                rLo = hi >> UInt64(shift - 64)
                rHi = 0
            } else {
                rLo = (lo >> UInt64(shift)) | (hi << UInt64(64 - shift))
                rHi = hi >> UInt64(shift)
            }
        }
        return TargetInt(lo: rLo, hi: rHi, kind: kind, pointerBits: pointerBits)
    }

    public func compare(to rhs: TargetInt) -> Int {
        if isSigned {
            let aNeg = isNegative
            let bNeg = rhs.isNegative
            if aNeg != bNeg { return aNeg ? -1 : 1 }
            return Self.cmp128Unsigned(lo, hi, rhs.lo, rhs.hi)
        }
        return Self.cmp128Unsigned(lo, hi, rhs.lo, rhs.hi)
    }

    public func converted(to targetKind: PrimitiveKind, wrapping: Bool, pointerBits: Int) -> TargetInt? {
        if wrapping {
            return TargetInt(lo: lo, hi: hi, kind: targetKind, pointerBits: pointerBits)
        }
        let targetSigned = targetKind.isSignedInteger
        if isNegative && !targetSigned { return nil }
        let candidate = TargetInt(lo: lo, hi: hi, kind: targetKind, pointerBits: pointerBits)
        // Round-trip check: if converting back yields the exact same signedness & bits, it was in range!
        if candidate.isNegative != isNegative { return nil }
        if candidate.lo != lo || candidate.hi != hi { return nil }
        return candidate
    }

    /// The one arithmetic of constants, wrapping or checked as `op` says (§4.1);
    /// `nil` where it has no value. The other operand of a shift is its amount.
    public func applying(_ op: BinaryOp, _ rhs: TargetInt, pointerBits: Int) -> TargetInt? {
        switch op {
        case .add: return adding(rhs, wrapping: false, pointerBits: pointerBits)
        case .sub: return subtracting(rhs, wrapping: false, pointerBits: pointerBits)
        case .mul: return multiplying(rhs, wrapping: false, pointerBits: pointerBits)
        case .wrapAdd: return adding(rhs, wrapping: true, pointerBits: pointerBits)
        case .wrapSub: return subtracting(rhs, wrapping: true, pointerBits: pointerBits)
        case .wrapMul: return multiplying(rhs, wrapping: true, pointerBits: pointerBits)
        case .div: return divided(by: rhs, pointerBits: pointerBits)
        case .rem: return remainder(dividingBy: rhs, pointerBits: pointerBits)
        case .shl: return shiftedLeft(by: rhs, pointerBits: pointerBits)
        case .shr: return shiftedRight(by: rhs, pointerBits: pointerBits)
        case .bitAnd: return TargetInt(lo: lo & rhs.lo, hi: hi & rhs.hi, kind: kind, pointerBits: pointerBits)
        case .bitOr: return TargetInt(lo: lo | rhs.lo, hi: hi | rhs.hi, kind: kind, pointerBits: pointerBits)
        case .bitXor: return TargetInt(lo: lo ^ rhs.lo, hi: hi ^ rhs.hi, kind: kind, pointerBits: pointerBits)
        default: return nil
        }
    }

    public var description: String {
        if let v = asInt64 { return "\(v)" }
        if let u = asUInt64 { return "\(u)" }
        return "0x\(String(hi, radix: 16))_\(String(lo, radix: 16))"
    }
}
