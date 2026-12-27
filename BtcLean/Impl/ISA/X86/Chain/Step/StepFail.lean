import BtcLean.Impl.ISA.X86.Chain.Step.StepReserve
import BtcLean.Impl.ISA.X86.Chain.Step.StepTest
import BtcLean.Impl.ISA.X86.Chain.Step.StepWipe

/-!
  # A failed block in a step of Core's chain activation on x86-64

  Checked claims:
  * `leads_stepFail`: the program reports the first entry of the list as the best failed one, clears
    the verdict and sets the flag of the caller. The chain selection stays.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs b t x y : Word} {c cap k bound total : Nat}
  {r u o : Nat → Word} {g : Flags} {m heap : Memory} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The code of the verdict has 32 bits. -/
private theorem code_five {m : Memory} {a : Word}
    (same : BitVec.setWidth 32 (readLE m a 4) = 5#32) : readLE m a 4 = 5#64 := by
  rw [read_front] at same ⊢
  bv_decide

/-- The program reports the entry `e` as a failed one. -/
private theorem fail_call {e : Word} (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S o heap)
    (call : CallRegs K r t u) (ret : readLE heap (r 4 - 400#64) 8 = 4308844#64) (u7 : u 7 = K.state)
    (u6 : u 6 = e) (known : e ∈ K.known)
    (next : ∀ q g out S', StepFrame p lib H W K A fs r m V R ts x y t (bound + c) b cap xs S' q
      out → S'.stage = S.stage → Calm K S.view S'.view →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1244#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64InvalidChainBase, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := call
  have ready := frame.here.bare (c := c) entry.stack u4 (callee_link u4 ret) df (room_less room
    (Nat.le_trans (Nat.add_le_add_right frame.cost c) enough))
  refine leads_handed (entry.calls.blames ready u7 u6 known) frame.here.saved.1.keep
    fun q g out q4 kept df' keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨rfl, calm, rfl⟩ := step.out
  rw [u4, ret]
  exact next q g out _ (frame.quiet u4 step same (call.back q4 kept df')).1 rfl calm

set_option maxRecDepth 65536 in
/-- The program reports a failed block. The register for the old tip has the address of the verdict
afterwards. -/
theorem leads_stepFail (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap)
    (stage : S.stage = ⟨k, true⟩) (mode : S.mode = 1#64) (code : S.code ≠ 5#64)
    (some : 0 < xs.length) (known : ∀ e ∈ xs, e ∈ K.known)
    (next : ∀ q g out S', StepEnd p lib H W K A fs r m k V R ts x y A.verdict (bound + c) b cap xs
      S' q out → Calm K S.view S'.view → S'.flag = 1#64 →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1208#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := entry.host
  have ⟨u4, u5, u15, df⟩ := frame.regs
  have ⟨_, ⟨s1, s2, s3, s4, s5⟩, _⟩ := frame.vars
  have stack := entry.stack
  have object : Owned (reads p) (writes p) 8 (A.verdict, 72) := frame.here.reason.object
  have mode' := frame.here.reason.mode
  rw [mode] at mode'
  have code'' := frame.here.reason.code
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  x_run code' 1222 1868
  x_run code' 1228 1244
  rw [ite_eq_right fun same => code (code''.symm.trans (code_five (by rwa [code''])))]
  have first := frame.vector.first
  obtain ⟨e, item⟩ : ∃ e, xs[0]? = Option.some e := ⟨_, List.getElem?_eq_getElem some⟩
  have mine := frame.vector.items 0 e item
  rw [Nat.mul_zero, BitVec.add_zero] at mine
  have shown : Owned (reads p) (writes p) 8 _ :=
    frame.vector.cell (i := 0) (Nat.lt_of_lt_of_le some frame.vector.fit)
  rw [Nat.mul_zero, BitVec.add_zero] at shown
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4308844#64) ⟨by region, by x_fact⟩ fun e0 ⟨push, ret⟩ => ?_
  refine fail_call entry room enough (frame.vary stack (push.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, .refl⟩)) frame.regs) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ret (by x_fact)
      (by x_fact) (known e (List.mem_of_getElem? item)) fun q g out S' frame same calm => ?_
  exact leads_stepWipe entry frame (same.trans stage) fun q g out done =>
    next q g out _ done calm rfl

end BtcLean.Impl.ISA.X86.Chain
