import BtcLean.Impl.ISA.X86.Chain.Tip.TipState
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoFrame

/-!
  # The state of `DisconnectTip` on x86-64

  Checked claims:
  * `UndoState.aside`, `UndoState.stored`: the description survives a step of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipRun TipState TipReady TipTurns
  TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs : Word} {r : Nat → Word} {m0 m mid heap : Memory}
  {i : Stage} {V V' : ChainView} {R ts us : List (Word × Nat)} {f : TipPhase}
  {own as bs S : List (Word × Nat)} {n k : Nat}

/-- The state of the program in the phase `f`. The program has the ranges `own` and those of the
verdict, and this is still the verdict on a valid block. -/
def UndoState (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fs : Word) (r : Nat → Word) (m : Memory) (i : Stage)
    (V : ChainView) (R ts us : List (Word × Nat)) (f : TipPhase) (V' : ChainView)
    (own : List (Word × Nat)) (n : Nat) (heap : Memory) : Prop :=
  TipState p lib H C K fs r m (undoDeep r)
    (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) f i V'
      (own ++ verdictParts T.verdict us) n heap ∧ VerdictAt (user p) H T.verdict 0#64 0#64 us heap

/-- The saved registers, the host and the changes since the entry. -/
theorem UndoState.base (h : UndoState p lib H C K T fs r m i V R ts us f V' own n heap)
    (base : Later (user p) m0 m) : TipSaved p lib fs r m heap ∧ Later (user p) m0 heap :=
  h.1.base base

/-- The state after a step of the program in the ranges `as` and on the stack. -/
theorem UndoState.aside
    (h : UndoState p lib H C K T fs r m i V R ts us f V' (as ++ bs) n mid)
    (step : Since H [] S k mid heap) (same : Frozen (user p) mid heap)
    (inside : ∀ q ∈ S, Part q (undoDeep r) ∨ ∃ s ∈ as, Part q s) :
    UndoState p lib H C K T fs r m i V R ts us f V' (as ++ bs) (n + k) heap := by
  obtain ⟨state, reason⟩ := h
  refine ⟨state.aside step same fun q mem => (inside q mem).imp_right fun ⟨s, own, part⟩ =>
    ⟨s, by simp [own], part⟩, ?_⟩
  obtain ⟨_, _, _, run⟩ := state
  rw [List.append_assoc] at run
  exact reason.settled ((run.still (X := []) step (by simp) inside).mono fun _ mem =>
    List.mem_append_right _ mem)

/-- The state after the store of values in the ranges `as`. -/
theorem UndoState.stored
    (h : UndoState p lib H C K T fs r m i V R ts us f V' (as ++ bs) n mid)
    (step : Changes S mid heap)
    (inside : ∀ q ∈ S, RV64.Span (writes p) q.1 q.2 ∧ ∃ s ∈ as, Part q s) :
    UndoState p lib H C K T fs r m i V R ts us f V' (as ++ bs) n heap :=
  h.aside (k := 0) (.changes step fun q mem =>
      have ⟨_, s, own, part⟩ := inside q mem
      used_part (h.1.owned (b := s) (by simp [own])) part)
    (changes_frozen (p := user p) step fun q mem => (inside q mem).1)
    fun q mem => .inr (inside q mem).2

end BtcLean.Impl.ISA.X86.Chain
