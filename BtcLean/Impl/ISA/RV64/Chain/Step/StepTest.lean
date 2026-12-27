import BtcLean.Impl.ISA.RV64.Chain.Step.StepPick

/-!
  # The test of a block in Core's chain activation on RV64

  Checked claims:
  * `Tested.calm`: the result of the test survives a function that keeps the chain selection.
  * `leads_stepTest`: the program calls `ConnectTip` for an entry, and it gives the reference to the
    block back.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell e t v w x y b z : Word}
  {a c g j k l n cap bound total : Nat} {r u : Nat → Word} {m heap : Memory} {V X Y : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S S' : StepPoint}
  {post : State → Prop}

/-- `ConnectTip` has looked at the entry `e`, which has the height `n` in the branch. If the result
`v` is not zero, the block connects, and it is the new tip. If the result is zero, the block has
failed, and the verdict tells why. -/
def Tested (K : ChainPlace) (bs : Branch) (fits : List Word → Word → Prop) (V : ChainView)
    (a n : Nat) (e v : Word) (S : StepPoint) : Prop :=
  v ≠ 0#64 ∧ (S.mode = 0#64 ∧ S.code = 0#64) ∧ (∃ X, Advanced K bs fits V a n none X ∧
      fits X.active e ∧ S.view.active = X.active ++ [e] ∧ Alike K X S.view) ∨
    v = 0#64 ∧ S.mode = 1#64 ∧ S.code ≠ 5#64 ∧ Advanced K bs fits V a n (some e) S.view

/-- The result survives a function that keeps the chain selection and the verdict. -/
theorem Tested.calm (h : Tested K bs fits V a n e v S) (calm : Calm K S.view S'.view)
    (mode : S'.mode = S.mode) (code : S'.code = S.code) (known : e ∈ K.known) :
    Tested K bs fits V a n e v S' := by
  rcases h with ⟨some, valid, X, advanced, fit, active, alike⟩ | ⟨none, one, two, advanced⟩
  · exact .inl ⟨some, by rwa [mode, code], X, advanced, fit, calm.1.trans active,
      alike.trans calm.2⟩
  · exact .inr ⟨none, mode.trans one, code ▸ two, advanced.calm calm.1 calm.2 fun x same => by
      obtain rfl := Option.some.inj same
      exact known⟩

/-- What the program does behind the test. -/
abbrev TestNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e z : Word) (g l : Nat) (post : State → Prop) : Prop :=
  ∀ q out S', StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S' q out →
    S'.Open k → Tested K bs fits V a n e (q 18) S' → RoundRegs r b z g l q out →
      Leads p lib ⟨coreRV64ActivateStepBase + 592#64, q, out⟩ post

/-- What the program does behind the call of `ConnectTip`. -/
private abbrev CallNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (j : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (b : Word) (cap : Nat) (xs : List Word)
    (e w z : Word) (g l : Nat) (post : State → Prop) : Prop :=
  ∀ q out S', StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S' q out →
    S'.Open j → Tested K bs fits V a n e (q 18) S' → RoundRegs r b z g l q out →
      q 19 = w → Leads p lib ⟨coreRV64ActivateStepBase + 568#64, q, out⟩ post

/-- What `ConnectTip` needs to know about the entry. -/
private theorem test_entry (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e)
    (pos : 0 < n)
    (state : Climbing p lib H W K A fits cell r m j V R ts x y t bs a n bound b cap xs S u heap) :
    ∃ d, S.view.active.getLast? = some d ∧ e ∈ K.known ∧ K.tree.prev e = d ∧
      Sound S.view.status e ∧ S.view.active.length + 1 < 2 ^ 31 ∧
        48 * (S.view.active.length + 1) ≤ largeLimit := by
  have advanced := state.advanced
  have known := path.known e (List.mem_of_getElem? at_)
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [path_length] at lt
  have short := path.short
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  obtain ⟨d, before⟩ := path_get (bs := bs) (i := n) (by omega)
  refine ⟨d, ?_, known, ?_, ?_, ?_, ?_⟩
  · rw [advanced.active, List.take_add_one, before]
    simp
  · have prev := path_previous (path.branch.frozen state.here.run.later)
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
  · have many := path.few
    rw [advanced.active, List.length_take, path_length]
    omega

/-- The program calls `ConnectTip`. -/
private theorem test_call (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e) (pos : 0 < n)
    (room : ∃ i, H.room m (i + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits cell r m j V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b z g l u heap) (u19 : u 19 = w)
    (picked : Picked A r e k j v w heap) (u1 : u 1 = coreRV64ActivateStepBase + 566#64)
    (u10 : u 10 = K.state) (u11 : u 11 = A.verdict) (u12 : u 12 = e) (u13 : u 13 = r 2 - 344#64)
    (u14 : u 14 = A.trace) (u15 : u 15 = A.pool)
    (next : CallNext p lib H W K A fits cell r m j V R ts x y t bs a n (bound + c) b cap xs e w z g
      l post) : Leads p lib ⟨coreRV64ConnectTipBase, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  obtain ⟨one, two, pair⟩ := picked
  have stack := entry.stack
  obtain ⟨d, last, known, prev, sound, small, many⟩ := test_entry path at_ pos state
  have ready := state.here.ready (c := c) u2 (by rw [u1]; decide) stack (room_less room
    (Nat.le_trans (Nat.add_le_add_right state.cost c) enough))
  obtain ⟨z', stage, le⟩ := state.stage
  rw [stage] at ready
  have reason := state.here.reason
  rw [state.valid.1, state.valid.2] at reason
  have own := state.here.run.own (slotPart r) (by simp)
  have part : Part (u 13, 16) (slotPart r) := by
    rw [u13]
    region
  have two' : readLE heap (u 13 + 8#64) 8 = w := by
    rw [u13]
    rv_fact
  have few : j ≤ 2 ^ 30 := pair.elim (fun h => h.2.2 ▸ Nat.le_of_lt entry.few) fun h =>
    h.2.2.2.2 ▸ entry.few
  refine leads_handed (entry.calls.connects (x := v) (y := w) ready u10 u11 u12 u14 u15 reason
    last known prev sound small few (by omega) (by rw [u13]; region) (used_part own.1 part)
      (fun s mem => ?_) (by rw [u13]; exact one) two' ?_) state.here.saved.1.keep
        fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same => ?_
  · rw [callee_stack u2] at mem
    exact (own.2 s mem).mono_right part
  · exact pair.imp (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  obtain ⟨us, rfl, result⟩ := step.out
  obtain ⟨mode, code, reason, tested, stage'⟩ : ∃ mode code,
      VerdictAt p H A.verdict mode code us out ∧ Tested K bs fits V a n e (q 10)
        ⟨i', V', R', mode, code, us, S.blocks, S.cost + c, S.flag⟩ ∧
          StepPoint.Open ⟨i', V', R', mode, code, us, S.blocks, S.cost + c, S.flag⟩ j := by
    rcases result with ⟨rfl, some, fit, active, alike, reason⟩ |
      ⟨rfl, none, no, active, tips, flags, flag, code, other, reason⟩
    · refine ⟨_, _, reason, .inl ⟨some, ⟨rfl, rfl⟩, _, state.advanced, fit, active, alike⟩,
        _, rfl, ?_⟩
      rw [active, List.length_append]
      exact Nat.succ_le_succ le
    · exact ⟨_, code, reason, .inr ⟨none, rfl, other,
        state.advanced.stop at_ no active tips flags flag⟩, _, rfl, active ▸ le⟩
  obtain ⟨frame, copies⟩ := state.toStepFrame.told (q' := q) u2 step same reason ⟨q2.trans u2,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have slots : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 128 := copies (slotPart r) (by simp)
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  rw [u1]
  rv_run code' 568
  exact next _ out _ { frame with regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } stage' tested ⟨by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact⟩ (by rv_fact)

set_option maxRecDepth 65536 in
/-- The program calls `ConnectTip`. -/
private theorem test_connect (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e) (pos : 0 < n)
    (room : ∃ i, H.room m (i + total)) (enough : bound + c ≤ total)
    (state : Climbing p lib H W K A fits cell r m j V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b z g l u heap) (u12 : u 12 = e) (u19 : u 19 = w)
    (picked : Picked A r e k j v w heap)
    (next : CallNext p lib H W K A fits cell r m j V R ts x y t bs a n (bound + c) b cap xs e w z g
      l post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 552#64, u, heap⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  obtain ⟨spot, _⟩ := state.fixed
  have stack := entry.stack
  have keep := host.keep
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  rv_run code'
  exact test_call entry path at_ pos room enough { state with regs := ⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } ⟨by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, aim⟩ (by rv_fact) picked (by rv_fact; rfl) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) next

/-- The program gives the reference to the block back. -/
private theorem test_drop (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (known : e ∈ K.known) (room : ∃ i, H.room m (i + total)) (enough : bound + c ≤ total)
    (frame : StepFrame p lib H W K A cell r m V R ts x y t bound b cap xs S u heap)
    (stage : S.Open (k + 1)) (tested : Tested K bs fits V a n e (u 18) S)
    (regs : RoundRegs r b z g l u heap) (real : A.control ≠ 0#64)
    (u1 : u 1 = coreRV64ActivateStepBase + 888#64) (u10 : u 10 = A.control + 48#64)
    (u11 : u 11 = 18446744073709551615#64)
    (next : TestNext p lib H W K A fits cell r m k V R ts x y t bs a n (bound + c) b cap xs e z g l
      post) : Leads p lib ⟨8744580#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := frame.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have ready := frame.here.bare (c := c) u2 (by rw [u1]; decide) stack (room_less room
    (Nat.le_trans (Nat.add_le_add_right frame.cost c) enough))
  obtain ⟨z', stage, le⟩ := stage
  rw [stage] at ready
  refine leads_handed (entry.calls.drops ready real u10 u11) frame.here.saved.1.keep
    fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨more, rfl, calm, rfl⟩ := step.out
  obtain ⟨frame', copies⟩ := frame.quiet (q' := q) u2 step same ⟨q2.trans u2, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  have slots : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 128 := copies (slotPart r) (by simp)
  have code' := (entry.act.frozen frame'.here.run.later) .activateStep
  have q27 : q 27 = 1#64 := by rv_fact
  have q18 : q 18 = u 18 := by rv_fact
  rw [u1]
  have tested' := tested.calm (S' := ⟨⟨k, true, z'⟩, V', R', S.mode, S.code, S.texts, S.blocks,
    S.cost + c, S.flag⟩) calm rfl rfl known
  rw [← q18] at tested'
  rv_run code' 592
  rw [ite_eq_right more]
  exact next _ out _ { frame' with regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } ⟨z', rfl, calm.1 ▸ le⟩ tested'
      ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The program connects the entry `e`, or it finds that the block has failed. -/
theorem leads_stepTest (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (at_ : bs.path[n]? = some e) (pos : 0 < n)
    (room : ∃ i, H.room m (i + total)) (enough : bound + c + c ≤ total)
    (state : Climbing p lib H W K A fits cell r m j V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b z g l u heap) (u12 : u 12 = e) (u19 : u 19 = w) (threads : z ≠ 0#64)
    (picked : Picked A r e k j v w heap)
    (next : TestNext p lib H W K A fits cell r m k V R ts x y t bs a n (bound + c + c) b cap xs e z
      g l post) : Leads p lib ⟨coreRV64ActivateStepBase + 552#64, u, heap⟩ post := by
  refine test_connect entry path at_ pos room (Nat.le_of_add_right_le enough) state regs u12 u19
    picked fun q out S' frame stage tested regs q19 => ?_
  have ⟨host, _⟩ := frame.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := frame.regs
  have ⟨u8, u20, u26, u27, aim⟩ := regs
  have stack := entry.stack
  have keep := host.keep
  have code' := (entry.act.frozen frame.here.run.later) .activateStep
  obtain ⟨_, _, ⟨_, rfl, rfl⟩ | ⟨_, rfl, real, _, rfl⟩⟩ := picked
  · rv_run code' 592
    exact next q out S' { frame with cost := Nat.le_add_right_of_le frame.cost } stage tested regs
  · rv_run code' 592
    rw [ite_eq_right real]
    rv_run code'
    rw [ite_eq_right threads]
    rv_run code'
    exact test_drop entry (path.known e (List.mem_of_getElem? at_)) room enough { frame with
      regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ } stage (by rv_fact; exact tested) ⟨by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, aim⟩ real (by rv_fact; rfl) (by rv_fact) (by rv_fact) next

end BtcLean.Impl.ISA.RV64.Chain
