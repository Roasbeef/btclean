import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # Comparing the two current bytes in FindAndDelete

  The loop reads the script byte into ECX and compares CL with
  the pattern byte at RAX. Use the same flag representation as
  CMP with an immediate byte, with both bytes aligned to bit 63.

  Checked claims:
  * The linked compare reads one byte and writes only the flags.
  * The register and immediate forms agree for every register value.
  * ZF and CF record equality and unsigned order of the two bytes.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The linked loop compares CL against the byte addressed by RAX. -/
theorem cmpByteReg_decode :
    decodeAt coreAMD64FindAndDelete 373 =
      some (.cmpByteReg (.mem false (some 0) none 0 0) 1, 2) :=
  by decide +kernel

/-- A low register byte may be compared against memory. The decoder
rejects high bytes, truncation, unsupported addressing and the
listed prefixes, and preserves the earlier immediate comparison. -/
theorem cmpByteReg_forms :
    decodeExact [0x38, 0x00] = some (.cmpByteReg (.mem false (some 0) none 0 0) 0) ∧
    decodeExact [0x38, 0x5b, 0xff] = some (.cmpByteReg (.mem false (some 3) none 0 (-1)) 3) ∧
    decodeExact [0x38, 0xc8] = none ∧
    decodeExact [0x38, 0x20] = none ∧
    decodeExact [0x38, 0x0d, 0, 0, 0, 0] = none ∧
    decodeExact [0x38] = none ∧
    decodeExact [0x38, 0x48] = none ∧
    decodeExact [0x40, 0x38, 0x08] = none ∧
    decodeExact [0x48, 0x38, 0x08] = none ∧
    decodeExact [0x66, 0x38, 0x08] = none ∧
    decodeExact [0x64, 0x38, 0x08] = none ∧
    decodeExact [0x80, 0x38] = none ∧
    decodeExact [0x80, 0x38, 0x80] = some (.cmpByte (.mem false (some 0) none 0 0) 128) :=
  by decide +kernel

private theorem scaled (x : Word) :
    (x <<< 56).toNat = (x.truncate 8).toNat * 2 ^ 56 := by
  rw [BitVec.toNat_shiftLeft]
  change _ = (x.toNat % 256) * 2 ^ 56
  omega

/-- The low eight bits of the register give exactly the same flags
and effects as an immediate byte with that value. -/
theorem cmpByteReg_agrees (s : State) (n r : Nat) (a : Operand) :
    execute (.cmpByteReg a r) n s =
      execute (.cmpByte a ((s.regs r).truncate 8)) n s := by
  have rhs : s.regs r <<< 56 = ((s.regs r).truncate 8).zeroExtend 64 <<< 56 := by
    apply BitVec.eq_of_toNat_eq
    rw [scaled, scaled]
    simp
  simp only [execute, rhs]

/-- At the linked instruction the single read is at RAX. Execution
advances by two, keeps all memory and registers, and computes the
flags from that byte and CL, in that order. -/
theorem cmpByteReg_step (p : Permissions) (s : State) :
    let op := Instruction.cmpByteReg (.mem false (some 0) none 0 0) 1
    (Allowed p s 2 op ↔ UserSpan p.readable (s.regs 0) 1) ∧
    execute op 2 s = some { s with
      pc := s.pc + 2
      flags := .compare true (readLE s.mem (s.regs 0) 1 <<< 56) (s.regs 1 <<< 56) } := by
  simp [Allowed, Operand.permitted, addressOf, execute, byteSource]

/-- Equality and borrow are determined by the two low bytes, even
when the other bits of either register contain arbitrary data. -/
theorem cmpByteReg_flags (a b : Word) :
    let flags := Flags.compare true (a <<< 56) (b <<< 56)
    flags.test 4 = some (a.truncate 8 == b.truncate 8) ∧
    flags.test 2 = some (decide ((a.truncate 8).toNat < (b.truncate 8).toNat)) := by
  simp only [Flags.test, Flags.zero, Flags.below, resize, ↓reduceIte, Option.some.injEq]
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, scaled, scaled, ← BitVec.toNat_inj]
    omega
  · rw [scaled, scaled]
    simp

end BtcLean.Impl.ISA.X86
