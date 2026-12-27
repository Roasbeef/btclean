import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Halted
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The frame of ContextualCheckBlock of Core on x86-64

  `ContextualCheckBlock` saves six registers in a frame of 808 bytes. The functions that it calls
  use up to 16736 bytes below that.

  Checked claims:
  * `leave`: the common end restores the registers and returns the result.
  * `Regs.keep`: the registers survive a call.
  * `Stage.store`: the function changes a part of its stack.
  * `Stage.moved`: a stage survives a call that keeps the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Branch FreshState Later Since taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v n n' a : Word}
  {m mid heap : Memory} {r u q : Nat → Word} {g : Flags} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch} {c d : Nat} {post : State → Prop} {S : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The common end returns the value of RAX. -/
theorem leave (host : Host p lib fs) (site : Site p H P a rest b r m)
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 808#64) (u0 : u 0 = v)
    (df : Forward u)
    (next : ∀ q g, q 0 = v → q 4 = r 4 + 8#64 → Keeps Wide.saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩ post := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .contextualCheckBlock
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- The registers survive a call. -/
theorem Regs.keep {l : List Nat} (h : Regs n r u) (keeps : Keeps l q u)
    (all : ∀ j ∈ [3, 4, 5, 12, 48], j ∈ l) : Regs n r q :=
  ⟨(keeps 3 (all 3 (by simp))).trans h.u3, (keeps 4 (all 4 (by simp))).trans h.u4,
    (keeps 5 (all 5 (by simp))).trans h.u5, (keeps 12 (all 12 (by simp))).trans h.u12, by
      unfold Forward
      rw [keeps 48 (all 48 (by simp))]
      exact h.df⟩

/-- The function changes a part of its stack. -/
theorem Stage.store (stage : Stage p H fs n c r m u heap)
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 4 - 17544#64, 17544)) :
    Since H [] (ranges r) c m mid ∧ FreshState (user p) H (r 6) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (stage.step.owned stackTaken) ((inside q mem).trans (.head (by decide)))
  exact ⟨stage.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    stage.fresh.since step fun q mem =>
      stateGap.mono ((inside q mem).trans (.head (by decide)))⟩

/-- A stage survives a call that keeps the frame. -/
theorem Stage.moved (stage : Stage p H fs n c r m u heap) (host : Host p lib fs)
    (stackTaken : H.Owned m (r 4 - 17544#64) 17552)
    (stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)) (step : Since H [] S d heap mid)
    (inside : ∀ q ∈ S, Part q (r 4 - 17544#64, 16744) ∨ Part q (r 4 - 784#64, 720))
    (later : Later (user p) heap mid) (regs : Regs n' r q) : Stage p H fs n' (c + d) r m q mid := by
  have whole (q : Word × Nat) (mem : q ∈ S) : Part q (r 4 - 17544#64, 17544) :=
    (inside q mem).elim (·.trans (by region)) (·.trans (by region))
  have taken := stage.step.owned stackTaken
  have frame := step.copy (taken_part taken (show Part (r 4 - 64#64, 72) _ by region))
    fun q mem => (inside q mem).elim
      (show Apart (r 4 - 17544#64, 16744) (r 4 - 64#64, 72) by region).mono
      (show Apart (r 4 - 784#64, 720) (r 4 - 64#64, 72) by region).mono
  have slots := step.copy (taken_part taken (show Part (r 4 - 800#64, 16) _ by region))
    fun q mem => (inside q mem).elim
      (show Apart (r 4 - 17544#64, 16744) (r 4 - 800#64, 16) by region).mono
      (show Apart (r 4 - 784#64, 720) (r 4 - 800#64, 16) by region).mono
  have index := stage.index
  have manager := stage.manager
  exact ⟨stage.saved.copied host later frame, regs, by x_fact, by x_fact,
    stage.later.trans later,
    stage.step.trans step (by simp) fun q mem => .inl ⟨_, by simp, whole q mem⟩,
    stage.fresh.since step fun q mem => stateGap.mono ((whole q mem).trans (.head (by decide)))⟩

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
