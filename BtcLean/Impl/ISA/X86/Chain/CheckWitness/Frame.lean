import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Halted
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The frame of CheckWitnessMalleation of Core on x86-64

  `CheckWitnessMalleation` saves six registers in a frame of 328 bytes. The functions that
  it calls use up to 16 KiB below that.

  Checked claims:
  * `leave`: the common end restores the registers and returns the result.
  * `Stage.store`: a change of the stack keeps the state of the caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Since taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m mid heap : Memory}
  {r u : Nat → Word} {fs v : Word} {b : BtcLean.Block} {g : Flags} {segwit height c : Nat}
  {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The function returns the value of RAX. -/
theorem leave (host : Host p lib fs) (site : Site p H segwit height b r m)
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 328#64) (u0 : u 0 = v)
    (df : Forward u)
    (next : ∀ q g, q 0 = v → q 4 = r 4 + 8#64 → Keeps Wide.saved q r → Forward q →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 402#64, u, g, heap, fs⟩ post := by
  have link := site.link
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkWitnessMalleation
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

/-- The function changes a part of its stack. -/
theorem Stage.store {S : List (Word × Nat)} (stage : Stage p H fs c r m u heap)
    (stackTaken : H.Owned m (r 4 - 16728#64) 16736)
    (stateGap : Apart (r 4 - 16728#64, 16736) (r 2, 72)) (stores : Changes S heap mid)
    (inside : ∀ q ∈ S, Part q (r 4 - 16728#64, 16728)) :
    Since H [] (ranges r) c m mid ∧ FreshState (user p) H (r 2) mid := by
  have step : Since H [] S 0 heap mid := .changes stores fun q mem =>
    taken_part (stage.step.owned stackTaken) ((inside q mem).trans (.head (by decide)))
  exact ⟨stage.step.trans (d := 0) step (by simp) fun q mem => .inl ⟨_, by simp, inside q mem⟩,
    stage.fresh.since step fun q mem =>
      stateGap.mono ((inside q mem).trans (.head (by decide)))⟩

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
