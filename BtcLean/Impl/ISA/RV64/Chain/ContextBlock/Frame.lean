import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Site
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Stage

/-!
  # The frame of ContextualCheckBlock in Core on RV64

  `ContextualCheckBlock` saves 14 words in a frame of 800 bytes. The functions that it
  calls use up to 16688 bytes below that.

  Checked claims:
  * `Saved.copied`: the frame survives a call that keeps its bytes.
  * `exit`: the common end restores the registers and returns the result.
  * `Stage.store`: the function changes a part of its stack.
  * `Stage.moved`: a stage survives a call that keeps the frame.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u q : Nat → Word} {cell n n' : Word} {c d : Nat} {S : List (Word × Nat)}

/-- The frame survives a call that keeps its bytes. -/
theorem Saved.copied (h : Saved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 120#64) (r 2 - 120#64) 120)
    (guard : Copy mid heap cell cell 8) : Saved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := h
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The function returns the value of register 20. -/
theorem exit {v : Word} {post : State → Prop}
    (stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488))
    (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 800#64) (u21 : u 21 = cell)
    (kept : Keeps untouched u r) (u20 : u 20 = v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩ post := by
  have code' := saved.code .contextualCheckBlock
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- The function changes a part of its stack. -/
theorem Stage.store (stage : Stage p lib H cell n c r m u heap)
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 2 - 17488#64, 17488)) :
    Since H [] (ranges r) c m mid ∧ FreshState p H (r 11) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (stage.step.owned stackTaken) (inside q mem)
  exact ⟨stage.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    stage.fresh.since step fun q mem => stateGap.mono (inside q mem)⟩

/-- The registers survive a call. -/
theorem Regs.keep {l : List Nat} (h : Regs cell n r u) (keeps : Keeps l q u)
    (all : ∀ j ∈ 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: untouched, j ∈ l) : Regs cell n r q := by
  have one (j : Nat) (mem : j ∈ 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: untouched) : q j = u j :=
    keeps j (all j mem)
  exact ⟨(one 2 (by simp)).trans h.u2, (one 8 (by simp)).trans h.u8, (one 9 (by simp)).trans h.u9,
    (one 18 (by simp)).trans h.u18, (one 19 (by simp)).trans h.u19, (one 20 (by simp)).trans h.u20,
    (one 21 (by simp)).trans h.u21,
    fun j mem => (one j (by simp at mem ⊢; tauto)).trans (h.kept j mem)⟩

/-- A stage survives a call that keeps the frame. -/
theorem Stage.moved (stage : Stage p lib H cell n c r m u heap)
    (stackTaken : H.Owned m (r 2 - 17488#64) 17488)
    (stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)) (step : Since H [] S d heap mid)
    (inside : ∀ q ∈ S, Part q (r 2 - 17488#64, 17368)) (later : Later p heap mid)
    (host : Host p lib cell mid) (code : Linked p CoreBlockRV64.image mid)
    (regs : Regs cell n' r q) :
    Stage p lib H cell n' (c + d) r m q mid := by
  have whole (q : Word × Nat) (mem : q ∈ S) : Part q (r 2 - 17488#64, 17488) :=
    (inside q mem).trans (by region)
  have old := stage.saved.host
  refine ⟨stage.saved.copied host code (step.copy (taken_part (stage.step.owned stackTaken)
      (show Part (r 2 - 120#64, 120) _ by region)) fun q mem => ?_)
      (fixed_copy later old.guardFixed), regs, stage.later.trans later,
    stage.step.trans step (by simp) fun q mem => .inl ⟨_, by simp, whole q mem⟩,
    stage.fresh.since step fun q mem => stateGap.mono (whole q mem)⟩
  exact (show Apart (r 2 - 17488#64, 17368) (r 2 - 120#64, 120) by region).mono (inside q mem)

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
