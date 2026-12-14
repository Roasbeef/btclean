import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.EvalImages

/-!
  # The x86-64 register CMOVE in the equality handler

  The handler selects the empty vector when the equality bit
  is clear. The instruction uses the existing conditional move
  semantics and reads only the source register.

  Checked claims:
  * The linked CMOVE copies RAX to R14 exactly when ZF is set.
  * The decoder accepts 64-bit register forms, including both
    REX extension bits and aliases, and rejects other forms.
  * A missing zero flag stops execution. Both successful outcomes
    preserve flags and memory.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536 in
/-- The linked equality handler uses R14 as destination and RAX
as source at the exact offset following the second vector address. -/
theorem cmove_decode :
    decodeAt coreAMD64EvalScript 17889 = some (.cmov 4 14 (.reg 0), 4) :=
  by decide +kernel

/-- The two extension bits act independently and an alias is legal.
Memory sources, other widths, prefixes and truncated encodings fail. -/
theorem cmove_forms :
    decodeExact [0x48, 0x0f, 0x44, 0xf0] = some (.cmov 4 6 (.reg 0)) ∧
    decodeExact [0x49, 0x0f, 0x44, 0xf0] = some (.cmov 4 6 (.reg 8)) ∧
    decodeExact [0x4c, 0x0f, 0x44, 0xf0] = some (.cmov 4 14 (.reg 0)) ∧
    decodeExact [0x4d, 0x0f, 0x44, 0xff] = some (.cmov 4 15 (.reg 15)) ∧
    decodeExact [0x48, 0x0f, 0x44, 0x30] = none ∧
    decodeExact [0x48, 0x0f, 0x44, 0x35, 0, 0, 0, 0] = none ∧
    decodeExact [0x0f, 0x44, 0xf0] = none ∧
    decodeExact [0x44, 0x0f, 0x44, 0xf0] = none ∧
    decodeExact [0x66, 0x0f, 0x44, 0xf0] = none ∧
    decodeExact [0xf0, 0x48, 0x0f, 0x44, 0xf0] = none ∧
    decodeExact [0x48, 0x0f, 0x44] = none :=
  by decide +kernel

/-- A known ZF selects either the original source or the unchanged
register file. An unavailable ZF blocks the step. -/
theorem cmove_step (p : Permissions) (s : State) (n dst src : Nat) :
    let fall := { s with pc := s.pc + BitVec.ofNat 64 n }
    Allowed p s n (.cmov 4 dst (.reg src)) ∧
    execute (.cmov 4 dst (.reg src)) n s =
      s.flags.zero.map fun z =>
        if z then { fall with regs := put s.regs dst (s.regs src) } else fall := by
  refine ⟨trivial, ?_⟩
  cases h : s.flags.zero with
  | none => simp only [execute, Flags.test, h]; rfl
  | some z => cases z <;> simp only [execute, Flags.test, h] <;> rfl

end BtcLean.Impl.ISA.X86
