import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyState

/-!
  # The registers during `ConnectTip`
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open CoreSha (saved)
open Wide

variable {K : ChainPlace} {T : TipPlace} {cell e b t : Word} {r u q : Nat → Word}

/-- The registers while the program has the block of the entry `e` at `b`. The references to it are
counted at `t`. -/
def ApplyRegs (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e b t : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 8 = K.state ∧ u 18 = t ∧ u 20 = e ∧ u 23 = T.trace ∧ u 24 = T.pool ∧
    u 25 = cell ∧ u 26 = b ∧ Keeps [3, 4] u r

/-- A call keeps the registers of the program. -/
theorem ApplyRegs.kept (h : ApplyRegs K T cell r e b t u) (top : q 2 = r 2 - 1760#64)
    (saves : Keeps saved q u) : ApplyRegs K T cell r e b t q := by
  obtain ⟨u2, u8, u18, u20, u23, u24, u25, u26, kept⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩

/-- Prove `ApplyRegs` for the registers after some instructions. The values of the registers before
are in the context. -/
macro (name := applyRegsTactic) "apply_regs" : tactic => `(tactic| exact ⟨by rv_fact, by rv_fact,
  by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)

/-- The five other saved registers of the program have the same values. -/
def ApplyMore (q u : Nat → Word) : Prop :=
  q 9 = u 9 ∧ q 19 = u 19 ∧ q 21 = u 21 ∧ q 22 = u 22 ∧ q 27 = u 27

/-- A call keeps them. -/
theorem ApplyMore.of (saves : Keeps saved q u) : ApplyMore q u :=
  ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

/-- The registers before the program has the block. -/
def ApplyEarly (K : ChainPlace) (T : TipPlace) (cell : Word) (r : Nat → Word) (e : Word)
    (u : Nat → Word) : Prop :=
  u 2 = r 2 - 1760#64 ∧ u 8 = K.state ∧ u 9 = r 13 ∧ u 20 = e ∧ u 21 = T.verdict ∧
    u 23 = T.trace ∧ u 24 = T.pool ∧ u 25 = cell ∧ Keeps [3, 4] u r

/-- Prove `ApplyEarly` for the registers after some instructions. -/
macro (name := applyEarlyTactic) "apply_early" : tactic => `(tactic| exact ⟨by rv_fact, by rv_fact,
  by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩)

/-- A call keeps them. -/
theorem ApplyEarly.kept (h : ApplyEarly K T cell r e u) (top : q 2 = r 2 - 1760#64)
    (saves : Keeps saved q u) : ApplyEarly K T cell r e q := by
  obtain ⟨u2, u8, u9, u20, u21, u23, u24, u25, kept⟩ := h
  exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_keeps⟩

end BtcLean.Impl.ISA.RV64.Chain
