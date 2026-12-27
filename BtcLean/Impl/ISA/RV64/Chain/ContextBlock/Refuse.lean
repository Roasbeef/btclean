import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Halted
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Reject

/-!
  # A rejection, seen from the start of ContextualCheckBlock in Core on RV64

  Checked claims:
  * `Stage.refuse`: a rejection of a lock time or of the height leads to the common end.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a n o : Word} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {c : Nat} {f : Fault} {post : State → Prop}

/-- A rejection. -/
theorem Stage.refuse (site : Site p H P a rest b r m) (cover : CheckWitness.RejectCover p lib H)
    (stage : Stage p lib H cell n c r m u heap) (at_ : Refusal f o)
    (short : f = .height → u 22 ≤ 28#64 ∧ u 24 = r 2 - 504#64)
    (room : ∃ k, H.room m (k + (c + 4)))
    (next : ∀ u heap, Halted p lib H cell (c + 4) 0#64 r m u heap →
      RejectedState p H (r 11) 1#64 m heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + o, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have regs := stage.regs
  have refusing : Refusing p lib H cell f r u heap :=
    ⟨stage.saved.host, stage.saved.code, cover, stack, stackTaken, stateGap, stage.fresh,
      site.finality.frozen stage.later, site.texts.frozen stage.later, stage.step.left room,
      regs.u2, regs.u9, regs.u21, fun is => (short is).1, regs.kept⟩
  have old := stage.saved.host
  refine (refused at_ refusing fun is => (short is).2).bind ?_
  rintro ⟨_, w, fin⟩ ⟨pc, w2, w21, w20, kept, host, code, later, step, rejected⟩
  dsimp only at pc w2 w21 w20 kept host code later step rejected
  subst pc
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := old
  have saved := stage.saved.copied host code (step.copy (taken_part stackTaken
    (show Part (r 2 - 120#64, 120) _ by region))
    (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
    (fixed_copy later guardFixed)
  refine next w fin ⟨saved, w2, w21, w20, kept, stage.later.trans later,
    stage.step.trans step (by simp) ?_⟩ (rejected.before stage.step)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨.inl ⟨_, .inl rfl, .refl⟩, .inl ⟨(r 2 - 17488#64, 17488), by simp, by region⟩⟩

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
