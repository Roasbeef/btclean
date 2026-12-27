import BtcLean.Impl.ISA.RV64.Chain.Step.StepTest
import BtcLean.Impl.ISA.X86.Chain.Step.StepPick

/-!
  # The test of a block in Core's chain activation on x86-64

  Checked claims:
  * `leads_stepTest`: the program calls `ConnectTip` for an entry, and it gives the reference to the
    block back.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs e t v w x y b : Word}
  {a c d j k l n cap bound total : Nat} {r o u : Nat → Word} {g : Flags} {m heap : Memory}
  {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint}
  {post : State → Prop}

/-- The result of `ConnectTip` in the low byte of a register. -/
abbrev resultWord (v : Word) : Word := (v.setWidth 8).setWidth 64

/-- The result is zero if the low byte is zero. -/
theorem result_zero {v : Word} : resultWord v = 0#64 ↔ v.setWidth 8 = 0#8 := by
  unfold resultWord
  bv_decide

/-- What the program does behind the test. -/
abbrev TestNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e : Word) (d l : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S', StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S' q out →
    S'.Open k → Tested K bs fits V a n e (resultWord (q 13)) S' →
      RoundRegs r b d l q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1007#64, q, g, out, fs⟩ post

/-- What the program does behind the call of `ConnectTip`. -/
private abbrev CallNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (j : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e w : Word) (d l : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S', StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S' q out →
    S'.Open j → Tested K bs fits V a n e (resultWord (q 0)) S' →
      RoundRegs r b d l q out → q 12 = w →
        Leads p lib ⟨coreAMD64ActivateStepBase + 934#64, q, g, out, fs⟩ post

/-- What `ConnectTip` needs to know about the entry. -/
private theorem test_entry (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e)
    (pos : 0 < n)
    (state : Climbing p lib H W K A fits fs r m j V R ts x y t bs a n bound b cap xs S u heap) :
    ∃ d, S.view.active.getLast? = some d ∧ e ∈ K.known ∧ K.tree.prev e = d ∧
      Sound S.view.status e ∧ S.view.active.length + 1 < 2 ^ 31 := by
  have advanced := state.advanced
  have known := path.known e (List.mem_of_getElem? at_)
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [path_length] at lt
  have short := path.short
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  obtain ⟨d, before⟩ := path_get (bs := bs) (i := n) (by omega)
  refine ⟨d, ?_, known, ?_, ?_, ?_⟩
  · rw [advanced.active, List.take_add_one, before]
    simp
  · have prev := path_previous (p := user p) (path.branch.frozen state.here.run.later)
      state.here.run.node.chain path.known lt
    rw [path_at (by omega)] at before
    rw [path_at lt] at at_
    rwa [Option.some.inj before, Option.some.inj at_] at prev
  · have sound := path.sound _ e advanced.low at_
    have flags := advanced.flags e known (by simp)
    unfold Sound at sound ⊢
    generalize S.view.status e = v at *
    generalize V.status e = w at *
    bv_decide
  · rw [advanced.active, List.length_take, path_length]
    omega

/-- The program calls `ConnectTip`. -/
private theorem test_call (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e) (pos : 0 < n)
    (room : ∃ i, H.room m (i + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits fs r m j V R ts x y t bs a n bound b cap xs S o heap)
    (call : CallRegs K r t u) (ret : readLE heap (r 4 - 400#64) 8 = 4308534#64)
    (regs : RoundRegs r b d l u heap) (u12 : u 12 = w) (picked : Picked A r e k j v w heap)
    (u7 : u 7 = K.state) (u6 : u 6 = A.verdict) (u2 : u 2 = e) (u1 : u 1 = r 4 - 296#64)
    (u8 : u 8 = A.trace) (u9 : u 9 = A.pool)
    (next : CallNext p lib H W K A fits fs r m j V R ts x y t bs a n (bound + c) b cap xs e w d
      l post) : Leads p lib ⟨coreAMD64ConnectTipBase, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := call
  have ⟨u3, u14, begin, aim⟩ := regs
  obtain ⟨one, two, pair⟩ := picked
  have stack := entry.stack
  obtain ⟨d, last, known, prev, sound, small⟩ := test_entry path at_ pos state
  have ready := state.here.ready (c := c) stack u4 (callee_link u4 ret) df (room_less room
    (Nat.le_trans (Nat.add_le_add_right state.cost c) enough))
  obtain ⟨z', stage, le⟩ := state.stage
  rw [stage] at ready
  have reason := state.here.reason
  rw [state.valid.1, state.valid.2] at reason
  have own := state.here.run.own (slotPart r) (by simp)
  have part : Part (u 1, 16) (slotPart r) := by
    rw [u1]
    region
  have two' : readLE heap (u 1 + 8#64) 8 = w := by
    rw [u1]
    x_fact
  have few : j ≤ 2 ^ 30 := pair.elim (fun h => h.2.2 ▸ Nat.le_of_lt entry.few) fun h =>
    h.2.2.2.2 ▸ entry.few
  refine leads_handed (entry.calls.connects (x := v) (y := w) ready u7 u6 u2 u8 u9 reason
    last known prev sound small few (by omega) (by rw [u1]; region) (used_part own.1 part)
      (fun s mem => ?_) (by rw [u1]; exact one) two' ?_) state.here.saved.1.keep fun q g out q4 kept
          df' keeps
        ⟨i', V', R', E', step⟩ same => ?_
  · rw [callee_stack u4] at mem
    exact (own.2 s mem).mono_right part
  · exact pair.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨us, rfl, result⟩ := step.out
  obtain ⟨mode, code, reason, tested, stage'⟩ : ∃ mode code,
      VerdictAt (user p) H A.verdict mode code us out ∧ Tested K bs fits V a n e
        (resultWord (q 0)) ⟨i', V', R', mode, code, us, S.blocks, S.cost + c, S.flag⟩ ∧
          StepPoint.Open ⟨i', V', R', mode, code, us, S.blocks, S.cost + c, S.flag⟩ j := by
    rcases result with ⟨rfl, some, fit, active, alike, reason⟩ |
      ⟨rfl, none, no, active, tips, flags, flag, code, other, reason⟩
    · refine ⟨_, _, reason, .inl ⟨mt result_zero.mp some, ⟨rfl, rfl⟩, _, state.advanced, fit,
        active, alike⟩, _, rfl, ?_⟩
      rw [active, List.length_append]
      exact Nat.succ_le_succ le
    · exact ⟨_, code, reason, .inr ⟨result_zero.mpr none, rfl, other,
        state.advanced.stop at_ no active tips flags flag⟩, _, rfl, active ▸ le⟩
  obtain ⟨frame, copies⟩ := state.toStepFrame.told u4 step same reason (call.back q4 kept df')
  have slots : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 144 := copies (slotPart r) (by simp)
  rw [u4, ret]
  exact next _ _ out _ frame stage' tested ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact)

set_option maxRecDepth 65536 in
/-- The program calls `ConnectTip`. -/
private theorem test_connect (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e) (pos : 0 < n)
    (room : ∃ i, H.room m (i + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits fs r m j V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b d l u heap) (u2 : u 2 = e) (u12 : u 12 = w)
    (picked : Picked A r e k j v w heap)
    (next : CallNext p lib H W K A fits fs r m j V R ts x y t bs a n (bound + c) b cap xs e w d
      l post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 908#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := state.here.saved.1
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have ⟨_, ⟨s1, s2, s3, s4, s5⟩, pool, _⟩ := state.vars
  have stack := entry.stack
  obtain ⟨one, two, pair⟩ := picked
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code'
  refine leads_pause (known := fun e => Changes [(r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4308534#64 ∧ readLE e (r 4 - 296#64) 8 = v ∧
      readLE e (r 4 - 288#64) 8 = w ∧ readLE e (r 4 - 392#64) 8 = b ∧
        readLE e (r 4 - 320#64) 4 = BitVec.ofNat 64 d)
          ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩
            fun mid ⟨step, ret, one, two, begin, aim⟩ => ?_
  exact test_call entry path at_ pos room enough (state.vary stack (step.parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)) state.regs) ⟨by x_fact, by x_fact,
      by x_fact, by x_fact⟩ ret ⟨by x_fact, by x_fact, begin, aim⟩ (by x_fact) ⟨one, two, pair⟩
        (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact) next

/-- The low half of a word in memory. -/
theorem read_front {m : Memory} {a : Word} : readLE m a 4 = readLE m a 8 &&& 0xffffffff#64 := by
  simp only [readLE]
  bv_decide

/-- A counter of 32 bits is one. -/
private theorem count_one {m : Memory} {a : Word} :
    (readLE m a 4).setWidth 32 = 1#32 ↔ readLE m a 4 = 1#64 := by
  rw [read_front]
  bv_decide

/-- The program copies the result as a 32-bit word. -/
private theorem result_word : resultWord (BitVec.setWidth 64 (BitVec.setWidth 32 v)) =
    resultWord v := by
  unfold resultWord
  bv_decide

/-- The result of the test for another copy of the result and another stage. -/
private theorem tested_moved {i : Stage} (h : Tested K bs fits V a n e (resultWord v) S)
    (same : resultWord w = resultWord v) :
    Tested K bs fits V a n e (resultWord w) { S with stage := i } := by
  rw [same]
  exact h

set_option maxRecDepth 65536 in
/-- The program gives the reference to the block back. -/
private theorem test_drop (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (frame : StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S u heap)
    (stage : S.Open (k + 1)) (tested : Tested K bs fits V a n e (resultWord (u 0)) S)
    (regs : RoundRegs r b d l u heap) (real : A.control ≠ 0#64) (u12 : u 12 = A.control)
    (next : TestNext p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs e d l
      post) : Leads p lib ⟨coreAMD64ActivateStepBase + 934#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := frame.here.saved.1
  have ⟨u4, u5, u15, df⟩ := frame.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have node := frame.here.run.node
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  have z := fixed_copy (p := user p) frame.here.run.later entry.threads.1.2
  have ⟨shown, _⟩ := entry.threads.1
  have threads := entry.threads.2
  obtain ⟨count, s, mem, part⟩ := entry.calls.counts node real
  obtain ⟨z', stage, le⟩ := stage
  rw [stage] at node
  obtain ⟨more, holds⟩ := entry.calls.drops node real
  x_run code' 942 1007
  rw [ite_eq_right real]
  x_run code' 971 1520
  rw [ite_eq_right fun same => more (by rw [read_front, same]; rfl)]
  x_run code' 1168
  rw [ite_eq_right threads]
  x_run code' 1007 1186
  rw [ite_eq_right (mt count_one.mp more)]
  refine leads_pause (known := fun out => Changes [(A.control + 8#64, 4)] heap out ∧
    readLE out (A.control + 8#64) 4 =
      ((readLE heap (A.control + 8#64) 4).setWidth 32 - 1#32).setWidth 64)
        ⟨by region, by x_fact; exact word_twice.trans (by rw [BitVec.sub_eq_add_neg]; rfl)⟩
          fun out ⟨step, value⟩ => ?_
  obtain ⟨frame, copies⟩ := frame.counted mem (.trans (.head (by decide)) part) step
    (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr
      (by region : RV64.Span (writes p) (A.control + 8#64) 4))) (holds step value)
        (regs := ⟨u4, u5, u15, df⟩)
  have slots : Copy heap out (r 4 - 392#64) (r 4 - 392#64) 144 := copies (slotPart r) (by simp)
  exact next _ _ out _ { frame with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } ⟨z', rfl,
      le⟩
    (tested_moved tested (by x_fact; exact result_word)) ⟨by x_fact, by x_fact, by x_fact,
        by x_fact⟩

set_option maxRecDepth 65536 in
/-- The program connects the entry `e`, or it finds that the block has failed. -/
theorem leads_stepTest (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (at_ : bs.path[n]? = some e) (pos : 0 < n)
    (room : ∃ i, H.room m (i + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits fs r m j V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b d l u heap) (u2 : u 2 = e) (u12 : u 12 = w)
    (picked : Picked A r e k j v w heap)
    (next : TestNext p lib H W K A fits fs r m k V R ts x y t bs a n (bound + c) b cap xs e d l
      post) : Leads p lib ⟨coreAMD64ActivateStepBase + 908#64, u, g, heap, fs⟩ post := by
  refine test_connect entry path at_ pos room enough state regs u2 u12 picked
    fun q g out S' frame stage tested regs q12 => ?_
  obtain ⟨_, _, ⟨_, rfl, rfl⟩ | ⟨_, rfl, real, _, rfl⟩⟩ := picked
  · have ⟨guard, guardFixed, keep, bytes, null⟩ := frame.here.saved.1
    have ⟨u4, u5, u15, df⟩ := frame.regs
    have ⟨u3, u14, begin, aim⟩ := regs
    have stack := entry.stack
    have code' := (entry.act.frozen frame.here.run.later) .activateStep
    x_run code' 1007
    exact next _ _ out S' { frame with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } stage
      (tested_moved tested (by x_fact; exact result_word)) ⟨by x_fact, by x_fact, by x_fact,
        by x_fact⟩
  · exact test_drop entry frame stage tested regs real q12 next

end BtcLean.Impl.ISA.X86.Chain
