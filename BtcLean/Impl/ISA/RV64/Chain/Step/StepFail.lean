import BtcLean.Impl.ISA.RV64.Chain.Step.StepReserve
import BtcLean.Impl.ISA.RV64.Chain.Step.StepWipe

/-!
  # A failed block in a step of Core's chain activation on RV64

  Checked claims:
  * `leads_stepFail`: the program reports the first entry of the list as the best failed one, clears
    the verdict and sets the flag of the caller. The chain selection stays.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell b t x y : Word} {c cap k bound total : Nat}
  {r u : Nat → Word} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The code of the verdict has 32 bits. -/
private theorem code_five {m : Memory} {a : Word}
    (same : BitVec.signExtend 64 (BitVec.setWidth 32 (readLE m a 4)) = 5#64) :
    readLE m a 4 = 5#64 := by
  have small := low_signed m a
  bv_decide

/-- The program reports the entry `e` as a failed one. -/
private theorem fail_call {e : Word} (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (u1 : u 1 = coreRV64ActivateStepBase + 730#64) (u10 : u 10 = K.state) (u11 : u 11 = e)
    (known : e ∈ K.known)
    (next : ∀ q out S', StepFrame p lib H W K A cell r m V R ts x y t (bound + c) b cap xs S' q
      out → S'.stage = S.stage → Calm K S.view S'.view →
        Leads p lib ⟨coreRV64ActivateStepBase + 730#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64InvalidChainBase, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := frame.regs
  have ready := frame.here.bare (c := c) u2 (by rw [u1]; decide) entry.stack (room_less room
    (Nat.le_trans (Nat.add_le_add_right frame.cost c) enough))
  refine leads_handed (entry.calls.blames ready u10 u11 known) frame.here.saved.1.keep
    fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨rfl, calm, rfl⟩ := step.out
  rw [u1]
  exact next q out _ (frame.quiet (q' := q) u2 step same ⟨q2.trans u2, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩).1 rfl calm

set_option maxRecDepth 65536 in
/-- The program reports a failed block. -/
theorem leads_stepFail (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (mode : S.mode = 1#64) (code : S.code ≠ 5#64)
    (some : 0 < xs.length) (known : ∀ e ∈ xs, e ∈ K.known)
    (next : ∀ q out S', StepEnd p lib H W K A cell r m k V R ts x y t (bound + c) b cap xs S' q
      out → Calm K S.view S'.view → S'.flag = 1#64 →
        Leads p lib ⟨coreRV64ActivateStepBase + 810#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 700#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := frame.regs
  have stack := entry.stack
  have ⟨host, _⟩ := frame.here.saved
  have object := frame.here.reason.object
  have mode' := frame.here.reason.mode
  rw [mode] at mode'
  have code'' := frame.here.reason.code
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  rv_run code' 720 1152
  rv_run code' 720 730
  rw [ite_eq_right fun same => code (code''.symm.trans (code_five (by rwa [code''])))]
  have first := frame.vector.first
  obtain ⟨e, item⟩ : ∃ e, xs[0]? = Option.some e := ⟨_, List.getElem?_eq_getElem some⟩
  have mine := frame.vector.items 0 e item
  rw [Nat.mul_zero, BitVec.add_zero] at mine
  have shown := (frame.vector.cell (i := 0) (Nat.lt_of_lt_of_le some frame.vector.fit))
  rw [Nat.mul_zero, BitVec.add_zero] at shown
  rv_run code'
  refine fail_call entry room enough { frame with regs := ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } (by rv_fact; rfl) (by rv_fact)
      (by rv_fact) (known e (List.mem_of_getElem? item)) fun q out S' frame same calm => ?_
  exact leads_stepWipe entry frame (same.trans stage) fun q out done => next q out _ done calm rfl

end BtcLean.Impl.ISA.RV64.Chain
