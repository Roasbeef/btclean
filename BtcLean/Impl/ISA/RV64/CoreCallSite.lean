import BtcLean.Impl.ISA.RV64.CoreShaBack

/-!
  # The state of an RV64 routine behind a call

  Checked claims:
  * The condition on the callee-saved registers lists fourteen registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word State)
open CoreSha (saved)

/-- A routine with the stack pointer `sp` and the live registers `g`
continues at `pc`. -/
structure CallSite (sp : Word) (g : Nat → Word) (pc : Word) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = pc
  /-- The stack pointer. -/
  top : t.regs 2 = sp
  /-- The callee-saved registers. -/
  kept : ∀ j ∈ saved, t.regs j = g j

/-- The callee-saved registers one by one. -/
theorem saved_all {q : Nat → Prop} : (∀ j ∈ saved, q j) ↔
    q 3 ∧ q 4 ∧ q 8 ∧ q 9 ∧ q 18 ∧ q 19 ∧ q 20 ∧ q 21 ∧ q 22 ∧ q 23 ∧ q 24 ∧ q 25 ∧ q 26 ∧
      q 27 := by
  simp [saved]

end BtcLean.Impl.ISA.RV64.CoreSpend
