import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.X86.Access

/-!
  # Core's 32-bit signature capacity shift

  To grow a script, the builder adds half the target length to
  that length. FindAndDelete does the same in R14D. Only unprefixed
  D1 /5 register shifts and this one extended form are needed.
  The method grow of Go's bytes.Buffer halves a 64-bit register in the same way.
  The model tracks ZF for the shift. The following ADD replaces
  that flag state without consulting it.

  Checked claims:
  * The linked instructions shift ESI and add EAX to the result.
  * Memory operands, prefixes, other groups and truncation fail closed.
  * The shift drops the high 32 bits before computing the half.
  * The following ADD only records its own carry.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- SHR ESI,1 is immediately followed by ADD ESI,EAX in the builder. -/
theorem shrOne32_decode :
    decodeAt coreAMD64BuildSignatureScript 485 = some (.shrOne32 6, 2) ∧
    decodeAt coreAMD64BuildSignatureScript 487 =
      some (.add false (.reg 6) (.reg 0), 2) :=
  by decide +kernel

/-- D1 /5 accepts both ends of the unextended register range,
and R14D is the one extended register. The 64-bit form exists only for R8 to
R15. Other subopcodes, memory operands, prefixes and truncation fail to decode.
The 64-bit immediate shift still decodes. -/
theorem shrOne32_forms :
    decodeExact [0xd1, 0xe8] = some (.shrOne32 0) ∧
    decodeExact [0xd1, 0xef] = some (.shrOne32 7) ∧
    decodeExact [0xd1, 0x28] = none ∧
    decodeExact [0xd1, 0xe6] = none ∧
    decodeExact [0xd1, 0xfe] = none ∧
    decodeExact [0xd1] = none ∧
    decodeExact [0x66, 0xd1, 0xee] = none ∧
    decodeExact [0x48, 0xd1, 0xee] = none ∧
    decodeExact [0x49, 0xd1, 0xe8] = some (.shr (.reg 8) 1) ∧
    decodeExact [0x49, 0xd1, 0x28] = none ∧
    decodeExact [0x41, 0xd1, 0xee] = some (.shrOne32 14) ∧
    decodeExact [0x41, 0xd1, 0xef] = none ∧
    decodeExact [0x48, 0xc1, 0xee, 1] = some (.shr (.reg 6) 1) :=
  by decide +kernel

/-- The register-only shift truncates before shifting, clears the
upper half and tracks ZF. A carry test on the shift stops. -/
theorem shrOne32_step (p : Permissions) (s : State) (d : Nat) :
    let n := ((s.regs d).truncate 32).zeroExtend 64 >>> 1
    Allowed p s 2 (.shrOne32 d) ∧
    execute (.shrOne32 d) 2 s =
      some { s with pc := s.pc + 2, regs := put s.regs d n, flags := .shift n } ∧
    (Flags.shift n).test 4 = some (n == 0) ∧ (Flags.shift n).test 2 = none :=
  ⟨trivial, rfl, rfl, rfl⟩

/-- The following addition overwrites the shift flags without testing
them. Its tracked carry is the unsigned 32-bit addition carry. -/
theorem shrOne32_add (s : State) :
    let x := resize false (s.regs 6)
    let sum := resize false (s.regs 6 + s.regs 0)
    execute (.add false (.reg 6) (.reg 0)) 2 s =
      some { s with
        pc := s.pc + 2
        regs := put s.regs 6 sum
        flags := .bit (decide (sum.toNat < x.toNat)) } := rfl

end BtcLean.Impl.ISA.X86
