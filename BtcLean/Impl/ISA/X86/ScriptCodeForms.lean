import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.X86.Access

/-!
  # Instructions that only longer script codes reach on x86-64

  A script code above the inline limit, or with separators, reaches code
  that the 25-byte key-hash script does not. Four instruction forms occur
  only there.

  Checked claims:
  * Each linked site decodes to the listed operation.
  * Nearby encodings of other registers and masks are rejected.
  * The complement clears the upper half and leaves the flags alone.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The deletion tests a four-byte bit twice and halves a length once. -/
theorem deleteForms_decode :
    decodeAt coreAMD64FindAndDelete 736 = some (.testRegMask 0 false 4, 2) ∧
    decodeAt coreAMD64FindAndDelete 1493 = some (.testRegMask 0 false 4, 2) ∧
    decodeAt coreAMD64FindAndDelete 1443 = some (.shrOne32 14, 3) := by
  decide +kernel

/-- The serializer complements a length and widens another. -/
theorem serializeForms_decode :
    decodeAt coreAMD64SignatureHash 1226 = some (.notEdx, 2) ∧
    decodeAt coreAMD64SignatureHash 1267 = some (.movsxd 0 (.reg 0), 2) := by
  decide +kernel

/-- The 64-bit complement is an instruction of its own. Other registers,
prefixes and incomplete forms are rejected. -/
theorem scriptCodeForms_limits :
    decodeExact [0xf7, 0xd2] = some .notEdx ∧
    decodeExact [0x48, 0x98] = some (.movsxd 0 (.reg 0)) ∧
    decodeExact [0xf7, 0xd1] = none ∧
    decodeExact [0x41, 0xf7, 0xd2] = none ∧
    decodeExact [0x48, 0xf7, 0xd2] = some (.notReg 2) ∧
    decodeExact [0xf7, 0x12] = none ∧
    decodeExact [0x98] = none ∧
    decodeExact [0x49, 0x98] = none ∧
    decodeExact [0xf7, 0xd2, 0] = none ∧
    decodeExact [0x48, 0x98, 0] = none := by
  decide +kernel

/-- NOT EDX writes the 32-bit complement and changes no flag. -/
theorem notEdx_step (p : Permissions) (s : State) :
    Allowed p s 2 .notEdx ∧
    execute .notEdx 2 s = some { s with
      pc := s.pc + 2
      regs := put s.regs 2 (((~~~(s.regs 2)).truncate 32).zeroExtend 64) } :=
  ⟨trivial, rfl⟩

/-- CDQE is a signed move from EAX to RAX. -/
theorem cdqe_step (p : Permissions) (s : State) :
    Allowed p s 2 (.movsxd 0 (.reg 0)) ∧
    execute (.movsxd 0 (.reg 0)) 2 s = some { s with
      pc := s.pc + 2
      regs := put s.regs 0 (((s.regs 0).truncate 32).signExtend 64) } := by
  refine ⟨trivial, ?_⟩
  simp [execute, write, source, resize]

end BtcLean.Impl.ISA.X86
