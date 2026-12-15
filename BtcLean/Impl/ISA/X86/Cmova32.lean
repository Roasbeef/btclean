import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.CoreSignatureImages

/-!
  # The physical count selection in FindAndDelete

  The routine discards the bias on a long signature push and
  retains the direct count otherwise. The linked instruction uses
  register operands and the unsigned above condition, CF = ZF = 0.

  Checked claims:
  * The linked conditional move selects EDX for EAX at +49.
  * The 32-bit form accepts only unprefixed register operands.
  * A false condition preserves the low 32 bits. Both outcomes
    clear the upper half and leave flags and memory unchanged.
  * The existing 64-bit form leaves the whole destination unchanged
    on the false branch.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- The comparison of the stored length with 28 controls a three-byte
CMOVA from EDX into EAX in the linked deletion routine. -/
theorem cmova32_decode :
    decodeAt coreAMD64FindAndDelete 49 = some (.cmova32 0 2, 3) :=
  by decide +kernel

/-- Both register extremes and aliases decode. Memory sources, truncation,
other 32-bit conditions and redundant prefixes fail closed. REX.W still
selects the existing 64-bit form. -/
theorem cmova32_forms :
    decodeExact [0x0f, 0x47, 0xc7] = some (.cmova32 0 7) ∧
    decodeExact [0x0f, 0x47, 0xf8] = some (.cmova32 7 0) ∧
    decodeExact [0x0f, 0x47, 0xff] = some (.cmova32 7 7) ∧
    decodeExact [0x0f, 0x47, 0x02] = none ∧
    decodeExact [0x0f, 0x47] = none ∧
    decodeExact [0x0f, 0x46, 0xc2] = none ∧
    decodeExact [0x40, 0x0f, 0x47, 0xc2] = none ∧
    decodeExact [0x44, 0x0f, 0x47, 0xc2] = none ∧
    decodeExact [0x66, 0x0f, 0x47, 0xc2] = none ∧
    decodeExact [0x48, 0x0f, 0x47, 0xc2] = some (.cmov 7 0 (.reg 2)) :=
  by decide +kernel

/-- The three unsigned comparisons select the expected arms at the
storage boundary. An unknown condition blocks the instruction. -/
theorem cmova32_flags :
    (Flags.compare false 27 28).test 7 = some false ∧
    (Flags.compare false 28 28).test 7 = some false ∧
    (Flags.compare false 29 28).test 7 = some true ∧
    Flags.unknown.test 7 = none :=
  by decide +kernel

/-- Either arm of CMOVA32 clears the upper half. The source is selected
only on an unsigned above comparison and the step preserves flags. -/
theorem cmova32_step (p : Permissions) (s : State) (n dst src : Nat) :
    let fall := { s with pc := s.pc + BitVec.ofNat 64 n }
    Allowed p s n (.cmova32 dst src) ∧
    execute (.cmova32 dst src) n s =
      (s.flags.test 7).map fun take =>
        let val := if take then s.regs src else s.regs dst
        { fall with regs := put s.regs dst ((val.truncate 32).zeroExtend 64) } := by
  refine ⟨trivial, ?_⟩
  cases h : s.flags.test 7 <;> simp only [execute, h] <;> rfl

/-- The 64-bit conditional move still leaves the entire register
file intact on a false condition. -/
theorem cmova64_skip (s : State) (n dst src : Nat) (skip : s.flags.test 7 = some false) :
    execute (.cmov 7 dst (.reg src)) n s =
      some { s with pc := s.pc + BitVec.ofNat 64 n } := by
  simp only [execute, skip]
  rfl

end BtcLean.Impl.ISA.X86
