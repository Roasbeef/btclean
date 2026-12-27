import BtcLean.Impl.ISA.RV64.Chain.Stamp
import BtcLean.Impl.ISA.RV64.Chain.Step.StepBlocks
import BtcLean.Impl.ISA.RV64.Chain.Step.StepDisconnect
import BtcLean.Impl.ISA.RV64.Chain.Step.StepDone

/-!
  # The end of a step of Core's chain activation on RV64

  After the last block the program puts the transactions of disconnected blocks back into the pool
  of waiting transactions and updates the warnings. Then it returns its memory.

  Checked claims:
  * `leads_stepTail`: the function returns one, and the chain selection stays as it is.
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

/-- What the program does at the offset `i` after some calls that did not change the chain
selection. -/
private abbrev EndNext (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (cell : Word) (r : Nat → Word) (m : Memory) (k : Nat)
    (V : ChainView) (R ts : List (Word × Nat)) (x y t : Word) (bound : Nat) (b : Word) (cap : Nat)
    (xs : List Word) (S : StepPoint) (i : Word) (post : State → Prop) : Prop :=
  ∀ q out S', StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S' q out →
    Calm K S.view S'.view → S'.flag = S.flag →
      Leads p lib ⟨coreRV64ActivateStepBase + i, q, out⟩ post

/-- A function that does not change the chain selection. It returns to the offset `i`. -/
private theorem end_call {pc i : Word} {out : NodeClaim} {more : (Nat → Word) → Prop}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (u1 : u 1 = coreRV64ActivateStepBase + i)
    (link : (coreRV64ActivateStepBase + i).toNat % 2 = 0)
    (call : CallReady p H W K m c 1048576 S.stage S.view S.rest [] u heap →
      Performs p lib H W K c 1048576 S.view S.rest [] pc u heap out)
    (rests : ∀ {q i' V' R' E' heap}, out q i' V' R' E' heap →
      more q ∧ Rests K S.stage S.view [] q i' V' R' E' heap)
    (next : ∀ q fin S', StepEnd p lib H W K A cell r m k V R ts x y t (bound + c) b cap xs S' q
      fin → Calm K S.view S'.view → S'.flag = S.flag → more q → Keeps CoreSha.saved q u →
        Leads p lib ⟨coreRV64ActivateStepBase + i, q, fin⟩ post) :
    Leads p lib ⟨pc, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ready := state.here.bare (c := c) u2 (by rwa [u1]) entry.stack (room_less room
    (Nat.le_trans (Nat.add_le_add_right state.cost c) enough))
  refine leads_handed (call ready) state.here.saved.1.keep
    fun q out q2 saves keeps ⟨i', V', R', E', step⟩ same => ?_
  obtain ⟨result, rest⟩ := rests step.out
  obtain ⟨state', calm⟩ := state.quiet (q' := q) u2 { step with out := rest } same ⟨q2.trans u2,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩
  rw [u1]
  exact next q out _ state' calm rfl result saves

set_option maxRecDepth 65536 in
/-- The program updates the warnings. -/
private theorem end_warn (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c ≤ total)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (next : EndNext p lib H W K A cell r m k V R ts x y t (bound + c) b cap xs S 852#64 post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 846#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨host, _⟩ := state.here.saved
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  rv_run code'
  exact end_call (t := t) (i := 852#64) (more := fun _ => True) entry room enough { state with
    regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩ } (by rv_fact; rfl) (by decide) (fun ready => entry.calls.warns ready
        (by rv_fact)) (fun rest => ⟨trivial, rest⟩) fun q fin S' state calm flag _ _ =>
          next q fin S' state calm flag

/-- The length of the active chain in the form of the program. -/
private theorem list_size {a : Word} {n : Nat} (small : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 ((a + BitVec.ofNat 64 (8 * n) - a).sshiftRight 3)) =
      BitVec.ofNat 64 n := by
  rw [add_sub_cancel_left, eighth (by omega), (height_form small).1]

set_option maxRecDepth 65536 in
/-- The program compares the pool of waiting transactions with the set of coins. -/
private theorem end_check (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c ≤ total)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (u8 : u 8 = A.waiting) (live : A.waiting ≠ 0#64)
    (next : EndNext p lib H W K A cell r m k V R ts x y t (bound + c + c) b cap xs S 846#64 post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 820#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨host, _⟩ := state.here.saved
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  rv_run code'
  refine end_call (t := t) (i := 826#64) (more := fun q => q 10 = A.coins) entry room
    (Nat.le_of_add_right_le enough) { state with
      regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ } (by rv_fact; rfl) (by decide) (fun ready => entry.calls.finds ready
          (by rv_fact)) id fun q fin S' state calm flag q10 saves => ?_
  have q8 : q 8 = A.waiting := by rv_fact
  clear * - entry room enough state calm flag q10 q8 live next
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨host, _⟩ := state.here.saved
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have chain := state.here.run.node.chain
  have fields := chain.fields
  have first := chain.first
  have last := chain.last
  rv_run code'
  refine end_call (t := t) (i := 846#64) (more := fun _ => True) entry room enough { state with
    regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_keeps⟩ } (by rv_fact; rfl) (by decide) (fun ready => entry.calls.checks ready live
        (by rv_fact) (by rv_fact) ?_) (fun rest => ⟨trivial, rest⟩) fun q out S'' state calm' flag'
          _ _ => next q out S'' state ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩
            (flag'.trans flag)
  simp only [↓readPut]
  exact list_size chain.short

set_option maxRecDepth 65536 in
/-- The program loads the pointer to the pool of waiting transactions at the offset 816, and it does
so at the offset 1144 too. -/
private theorem end_wait (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c ≤ total)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (next : EndNext p lib H W K A cell r m k V R ts x y t (bound + c + c) b cap xs S 846#64 post)
    {i : Word} (at_ : i = 816#64 ∨ i = 1144#64) :
    Leads p lib ⟨coreRV64ActivateStepBase + i, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨host, _⟩ := state.here.saved
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  obtain ⟨shown, value⟩ := entry.calls.waits state.here.run.node
  have done (q : Nat → Word) (regs : StepRegs K A r t q) :
      Leads p lib ⟨coreRV64ActivateStepBase + 846#64, q, heap⟩ post := next q heap S { state with
    regs := regs
    cost := (Nat.le_add_right_of_le (Nat.le_add_right_of_le state.cost)) } ⟨rfl, .refl⟩ rfl
  rcases at_ with rfl | rfl
  · rv_run code' 820 846
    refine leads_branch (fun none => done _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩) fun live => end_check entry room enough
        { state with regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_keeps⟩ } (by rv_fact) live next
  · rv_run code' 820 846
    refine leads_branch (fun none => ?_) fun live => end_check entry room enough { state with
      regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ } (by rv_fact) live next
    rv_run code' 846
    exact done _ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩

set_option maxRecDepth 65536 in
/-- If the program has disconnected blocks, it puts their transactions back into the pool of waiting
transactions. Then it checks this pool and updates the warnings. -/
private theorem end_updates (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c + c + c ≤ total)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (next : EndNext p lib H W K A cell r m k V R ts x y t (bound + c + c + c + c) b cap xs S 852#64
      post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 810#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨host, _⟩ := state.here.saved
  have ⟨z, _, _, slot18⟩ := state.vars
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have warn : EndNext p lib H W K A cell r m k V R ts x y t (bound + c + c + c) b cap xs S 846#64
      post := fun q out S' state calm flag => end_warn entry room enough state
    fun q out S'' state calm' flag' => next q out S'' state
      ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩ (flag'.trans flag)
  rv_run code' 816 1134
  refine leads_branch (fun zero => ?_) fun live => ?_
  · refine end_wait (i := 816#64) entry room (Nat.le_of_add_right_le (Nat.le_of_add_right_le
      enough)) { state with regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_keeps⟩ } (fun q out S' state calm flag => warn q out S'
          { state with cost := Nat.le_add_right_of_le state.cost } calm flag) (.inl rfl)
  · rv_run code'
    refine end_call (t := t) (i := 1144#64) (more := fun _ => True) entry room
      (Nat.le_of_add_right_le (Nat.le_of_add_right_le (Nat.le_of_add_right_le enough))) { state with
        regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_keeps⟩ } (by rv_fact; rfl) (by decide) (fun ready => ?_)
            (fun rest => ⟨trivial, rest⟩) fun q out S' state calm flag _ _ => end_wait
              (i := 1144#64) entry room (Nat.le_of_add_right_le enough) state
                (fun q out S'' state calm' flag' => warn q out S'' state
                  ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩ (flag'.trans flag)) (.inr rfl)
    refine state.stage.elim fun z stage => ?_
    rw [stage.1] at ready ⊢
    exact entry.calls.refills ready (by rv_fact) (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The program returns the block of the vector. -/
private theorem end_delete (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (next : ∀ q out, StepHere p lib H W K A cell r m V R ts x y { S with blocks := [] } out →
      StepRegs K A r t q → q 18 = 1#64 →
        Leads p lib ⟨coreRV64ActivateStepBase + 260#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 852#64, u, heap⟩ post := by
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have ⟨host, _⟩ := state.here.saved
  have stack := entry.stack
  have cover := entry.cover
  have first := state.vector.first
  have edge := state.vector.edge
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  rv_run code' 260 860
  rcases state.vector.live with ⟨rfl, zero⟩ | ⟨pos, real, live⟩
  · rw [ite_eq_left zero]
    have here := state.here
    refine next _ heap ?_ ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩ (by rv_fact)
    rwa [show { S with blocks := [] } = S by rw [← show S.blocks = [] from state.blocks]]
  · rw [ite_eq_right real]
    have mine : S.blocks = [(b, 8 * cap)] := by
      rw [state.blocks, vectorBlocks, ite_eq_right pos.ne']
    have limit := state.vector.small
    unfold largeLimit at limit
    have low : Part (r 2 - 432#64 - 4096#64, 4096) (stepStack r) := by region
    have keep := host.keep
    have start : Later p heap heap := .refl
    rv_run code'
    rv_heap (leads_delete (n := 8 * cap) cover.heaps (size := by rv_fact; simp)
      (small := by omega) (block := live))
      with v fin same' kept' release
    have newer := state.here.release (new := []) (.release release) same'
      (List.forall_mem_singleton.mpr low) (List.forall_mem_singleton.mpr (by dsimp only; omega))
        (by simp [mine]) (by simp) (by simp)
    have code' := (entry.act.frozen newer.run.later) .activateStep
    rv_run code' 260
    exact next _ fin newer ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_keeps⟩ (by rv_fact)

set_option maxRecDepth 65536 in
/-- The program restores the registers and returns. -/
private theorem end_return {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (saved : SelectSaved p lib cell r heap) (later : Later p m heap) (u2 : u 2 = r 2 - 432#64)
    (kept : Keeps [3, 4] u r) (u18 : u 18 = 1#64)
    (keeps : H.Keeps (stepRanges r K A V R ts) m heap)
    (done : ∀ q, q 10 = 1#64 → out q heap) :
    Leads p lib ⟨coreRV64ActivateStepBase + 266#64, u, heap⟩
      (Handed H ⟨coreRV64ActivateStepBase, r, m⟩ (stepRanges r K A V R ts) out) := by
  have stack := entry.stack
  have link := entry.link
  obtain ⟨host, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg⟩ := saved
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := (entry.act.frozen later) .activateStep
  rv_run code'
  rv_run code'
  exact handed_back link (by rv_fact) (by rv_fact) (by rv_keeps) keeps (done _ (by rv_fact))

/-- The program destroys the pool for the transactions of disconnected blocks, and it returns. -/
private theorem end_close {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : S.cost + c ≤ total)
    (here : StepHere p lib H W K A cell r m V R ts x y S heap) (stage : S.Open k)
    (blocks : S.blocks = []) (valid : S.mode = 0#64 ∧ S.code = 0#64)
    (u1 : u 1 = coreRV64ActivateStepBase + 266#64) (u2 : u 2 = r 2 - 432#64)
    (u10 : u 10 = A.pool) (kept : Keeps [3, 4] u r) (u18 : u 18 = 1#64)
    (done : ∀ q fin V' R', q 10 = 1#64 → StepDone p H W K A r m k V R ts x y
      { S with view := V', rest := R', cost := S.cost + c } fin → Calm K S.view V' → out q fin) :
    Leads p lib ⟨3597922#64, u, heap⟩
      (Handed H ⟨coreRV64ActivateStepBase, r, m⟩ (stepRanges r K A V R ts) out) := by
  have ready := here.bare (c := c) u2 (by rw [u1]; decide) entry.stack (room_less room enough)
  obtain ⟨z, stage, _⟩ := stage
  have news : z = S.stage.news := by rw [stage]
  rw [stage, news] at ready
  refine leads_handed (entry.calls.closes ready u10) here.saved.1.keep
    fun q fin q2 saves keeps ⟨i, V', R', E', step⟩ same => ?_
  obtain ⟨saved, calm, result⟩ := here.done entry.pool blocks valid u2 step same
  rw [u1]
  exact end_return entry saved result.later (q2.trans u2) (by rv_keeps) (by rv_fact)
    result.moved.keeps fun q' one => done q' fin V' R' one result calm

/-- After the last block the program updates the pool of waiting transactions and the warnings,
returns its memory, and returns one. The chain selection stays. -/
theorem leads_stepTail {out : (Nat → Word) → Memory → Prop}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + c + c + c + c + c ≤ total)
    (state : StepEnd p lib H W K A cell r m k V R ts x y t bound b cap xs S u heap)
    (done : ∀ q fin S', q 10 = 1#64 → StepDone p H W K A r m k V R ts x y S' fin →
      Calm K S.view S'.view → S'.flag = S.flag → S'.cost ≤ bound + c + c + c + c + c →
        out q fin) :
    Leads p lib ⟨coreRV64ActivateStepBase + 810#64, u, heap⟩
      (Handed H ⟨coreRV64ActivateStepBase, r, m⟩ (stepRanges r K A V R ts) out) := by
  refine end_updates entry room (Nat.le_of_add_right_le enough) state
    fun q fin S' state calm flag => end_delete entry state fun q fin here regs q18 => ?_
  clear * - entry room enough state here regs q18 done calm flag
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := regs
  have ⟨host, _⟩ := here.saved
  have code' := (entry.act.frozen here.run.later) .activateStep
  rv_run code'
  refine end_close (S := { S' with blocks := [] }) entry room
    (Nat.le_trans (Nat.add_le_add_right state.cost c) enough) here state.stage rfl state.valid
      (by rv_fact; rfl) (by rv_fact) (by rv_fact) (by rv_keeps) (by rv_fact)
        fun q fin V' R' q10 result calm' => ?_
  exact done q fin _ q10 result ⟨calm'.1.trans calm.1, calm.2.trans calm'.2⟩ flag
    (Nat.add_le_add_right state.cost c)

end BtcLean.Impl.ISA.RV64.Chain
