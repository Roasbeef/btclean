import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.Step.StepBlocks
import BtcLean.Impl.ISA.RV64.Chain.Step.StepFirst

/-!
  # The list of blocks to connect in Core's chain activation on RV64

  Checked claims:
  * `leads_stepReserve`: the program ends the loop at the best candidate, or it empties the vector
    and makes room for at most 32 entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {cell t x y b : Word}
  {a c k n cap bound need total : Nat} {r u : Nat → Word} {m heap : Memory} {V : ChainView}
  {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint} {post : State → Prop}

/-- The height of the last entry of the next list. The active chain has `n` entries, and the branch
has `size` entries. -/
def goal (n size : Nat) : Nat := min (n + 31) (size - 1)

/-- Eight times a number. -/
private theorem word_eight : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w
  bv_decide

/-- The number of entries that fit a block. -/
private theorem word_eighth (small : n < 2 ^ 60) :
    (BitVec.ofNat 64 (8 * n)).sshiftRight 3 = BitVec.ofNat 64 n := by
  have low : BitVec.ofNat 64 n < 1152921504606846976#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

/-- The difference of two heights. -/
private theorem height_less {i j : Nat} (le : i ≤ j) (small : j < 2 ^ 31) :
    ((BitVec.ofNat 64 j - BitVec.ofNat 64 i).setWidth 32).signExtend 64 =
      BitVec.ofNat 64 (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, ← (height_form (n := d) (by omega)).1, BitVec.ofNat_add]
  congr 1
  generalize BitVec.ofNat 64 d = w
  generalize BitVec.ofNat 64 i = v
  bv_decide

set_option maxRecDepth 65536 in
/-- The program stores the pointers to the new block `e`. -/
private theorem step_stored {e : Word} {S' : StepPoint} {mid : Memory} {v : Nat → Word}
    (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u mid)
    (copy : Copy mid heap (r 2 - 432#64) (r 2 - 432#64) 128)
    (here : StepHere p lib H W K A cell r m V R ts x y S' heap)
    (same : S'.stage = S.stage ∧ S'.view = S.view ∧ S'.mode = S.mode ∧ S'.code = S.code ∧
      S'.flag = S.flag)
    (blocks : S'.blocks = [(e, 8 * need)]) (cost : S'.cost ≤ bound + 1)
    (own : Owned p.readable p.writable 16 (e, 8 * need)) (nonzero : e ≠ 0#64)
    (live : H.block heap e (8 * need)) (some : 0 < need) (small : need ≤ 32)
    (regs : StepRegs K A r t v) (v19 : v 19 = 0#64) (v20 : v 20 = BitVec.ofNat 64 (8 * need))
    (v27 : v 27 = e)
    (next : ∀ q out S' e, Climbing p lib H W K A fits cell r m k V R ts x y t bs a n (bound + 1)
      e need [] S' q out → q 26 = v 26 → readLE out (r 2 - 416#64) 8 = readLE mid (r 2 - 416#64) 8 →
        Leads p lib ⟨coreRV64ActivateStepBase + 400#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 1056#64, v, heap⟩ post := by
  have stack := entry.stack
  have ⟨host, _⟩ := here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := regs
  have code' := (entry.act.frozen here.run.later) .activateStep
  rv_run code' 400
  refine leads_pause (known := fun out => Changes [(r 2 - 328#64, 24)] heap out ∧
    readLE out (r 2 - 328#64) 8 = e ∧ readLE out (r 2 - 320#64) 8 = e ∧
      readLE out (r 2 - 312#64) 8 = e + BitVec.ofNat 64 (8 * need))
    ⟨by region, by rv_fact, by rv_fact, (by rv_fact : _ = _ + e).trans (BitVec.add_comm _ e)⟩
      fun out ⟨step, first, last, edge⟩ => ?_
  have inside : Part (r 2 - 328#64, 24) (slotPart r) := by region
  have here' := here.stored stack step (List.forall_mem_singleton.mpr inside)
  have taken := used_part (here'.run.own (slotPart r) (by simp)).1 inside
  have off : Apart (slotPart r) (e, 8 * need) := by
    have := (List.pairwise_append.mp here.off).2.2 (e, 8 * need) (by simp [blocks]) (slotPart r)
      (by simp)
    exact this.symm
  have old := (here.run.own (e, 8 * need) (by simp [blocks])).1
  have since : Since H [] [(r 2 - 328#64, 24)] 0 heap out := .changes step
    (List.forall_mem_singleton.mpr (used_part (here.run.own (slotPart r) (by simp)).1 inside))
  have last' : readLE out (r 2 - 328#64 + 8#64) 8 =
      e + BitVec.ofNat 64 (8 * ([] : List Word).length) := by
    rw [List.length_nil]
    rv_fact
  have still {q : Word × Nat} (part : Part q (slotPart r)) (off : Apart (r 2 - 328#64, 24) q) :
      Copy mid out q.1 q.1 q.2 :=
    copy_trans (changes_copy step (List.forall_mem_singleton.mpr off)) (copy_part copy part)
  refine next _ out S' e (state.renew here' same (fun s mem => ?_) ⟨by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ ⟨by region, taken,
      first, last', by rv_fact, Nat.zero_le _, by unfold largeLimit; omega,
        ⟨⟨?_, own.read⟩, own.write⟩, .inr ⟨some, nonzero, since.blocks _ _ (by omega) nonzero live
          (by simp)⟩, off.mono inside, fun i e item => by simp at item⟩ ?_ cost) (by rv_fact) ?_
  · revert s
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨still (q := (r 2 - 432#64, 16)) (by region) (by region),
      still (q := (r 2 - 408#64, 16)) (by region) (by region),
      still (q := (r 2 - 360#64, 8)) (by region) (by region)⟩
  · have := own.aligned
    dsimp only at this ⊢
    omega
  · rw [blocks, vectorBlocks, ite_eq_right (by omega)]
  · exact read_copied (still (q := (r 2 - 416#64, 8)) (by region) (by region))

set_option maxRecDepth 65536 in
/-- The program requests a block for `need` entries, and it returns the old one. -/
private theorem step_room (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < need) (small : need ≤ 32)
    (u8 : u 8 = b) (u14 : u 14 = BitVec.ofNat 64 need) (u18 : u 18 = BitVec.ofNat 64 (8 * cap))
    (next : ∀ q out S' e, Climbing p lib H W K A fits cell r m k V R ts x y t bs a n (bound + 1)
      e need [] S' q out → q 26 = u 26 →
        readLE out (r 2 - 416#64) 8 = readLE heap (r 2 - 416#64) 8 →
          Leads p lib ⟨coreRV64ActivateStepBase + 400#64, q, out⟩ post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 1028#64, u, heap⟩ post := by
  have ⟨here, ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, _, _, vector, blocks, cost, _⟩ :=
    state.toStepFrame
  have stack := entry.stack
  have cover := entry.cover
  have ⟨host, _⟩ := here.saved
  have keep := host.keep
  have last := vector.last
  have code' := (entry.act.frozen here.run.later) .activateStep
  rv_run code'
  rw [word_eight, List.length_nil, Nat.mul_zero, BitVec.add_zero, BitVec.sub_self]
  have used := here.run.node.owned _ (.head _)
  have low : Part (r 2 - 432#64 - 4096#64, 4096) (stepStack r) := by region
  have one : units (8 * need) = 1 := units_one (by omega)
  rv_heap (leads_new (n := 8 * need) cover.heaps (some := by omega)
    (small := by unfold largeLimit; omega) (room := by
      obtain ⟨j, all⟩ := room
      refine here.run.left ⟨j + (total - (S.cost + 1)), ?_⟩
      rwa [one, show j + (total - (S.cost + 1)) + (S.cost + 1) = j + total by omega]))
        with q out same kept' grant
  obtain ⟨e, q10⟩ : ∃ e, q 10 = e := ⟨_, rfl⟩
  rw [q10] at grant
  have own := granted_own grant
  have here' := here.grant grant same (List.forall_mem_singleton.mpr low)
  have code' := (entry.act.frozen here'.run.later) .activateStep
  rv_run code'
  rv_run code' 1056 1120
  have slots : Copy heap out (r 2 - 432#64) (r 2 - 432#64) 128 := keeps_copy kept'
    (here.run.own (slotPart r) (by simp)).1 (List.forall_mem_singleton.mpr (by region))
  rcases vector.live with ⟨rfl, zero⟩ | ⟨pos, real, live⟩
  · rw [ite_eq_left zero]
    exact step_stored entry state slots here' ⟨rfl, rfl, rfl, rfl, rfl⟩ (congrArg _ blocks)
      (Nat.add_le_add cost one.le) own grant.nonzero grant.live some small ⟨by rv_fact, by rv_fact,
        by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ (by rv_fact)
          (by rv_fact) (by rv_fact) fun q out S' e state q26 =>
            next q out S' e state (q26.trans (by rv_fact))
  · rw [ite_eq_right real]
    have mine : S.blocks = [(b, 8 * cap)] := by rw [blocks, vectorBlocks, ite_eq_right pos.ne']
    have limit := vector.small
    unfold largeLimit at limit
    rv_run code'
    rv_heap (leads_delete (n := 8 * cap) cover.heaps (small := by omega)
      (block := grant.blocks _ _ live)) with v fin same' kept' release
    have newer := here'.release (new := [(e, 8 * need)]) (.release release) same'
      (List.forall_mem_singleton.mpr low) (List.forall_mem_singleton.mpr (by dsimp only; omega))
        (by simp [mine]) (by simp [mine]) (by
          have := (List.pairwise_cons.mp here'.off).1 (b, 8 * cap) (by simp [mine])
          simpa using this.symm)
    have other := apart_ne ((unused_grant grant).apart (Heap.block_owned live)) (by omega)
      (by omega)
    have code' := (entry.act.frozen newer.run.later) .activateStep
    have slots' : Copy out fin (r 2 - 432#64) (r 2 - 432#64) 128 := keeps_copy kept'
      (here'.run.own (slotPart r) (by simp)).1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((List.pairwise_append.mp here.off).2.2 (b, 8 * cap) (by simp [mine]) (slotPart r)
          (by simp)), by region⟩)
    rv_run code' 1056
    exact step_stored entry state (copy_trans slots' slots) newer ⟨rfl, rfl, rfl, rfl, rfl⟩
      rfl
      (Nat.add_le_add cost one.le) own grant.nonzero (release.blocks _ _ grant.live other) some
        small ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_keeps⟩ (by rv_fact) (by rv_fact) (by rv_fact) fun q out S' e state q26 =>
            next q out S' e state (q26.trans (by rv_fact))

/-- The program goes on with an empty list that has room for the entries up to the height
`goal n bs.length`. -/
def Listed (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (post : State → Prop) : Prop :=
  ∀ q out S' e d, 0 < n → n < bs.length → Climbing p lib H W K A fits cell r m k V R ts x y t bs a n
    (bound + 1) e d [] S' q out → goal n bs.length - (n - 1) ≤ d → q 26 = BitVec.ofNat 64 (n - 1) →
      readLE out (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length) →
        Leads p lib ⟨coreRV64ActivateStepBase + 400#64, q, out⟩ post

/-- The vector is empty. The block is too short, or there is room. -/
private theorem step_emptied (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < n) (less : n < bs.length)
    (next : Listed p lib H W K A fits cell r m k V R ts x y t bs a n bound post)
    (aim : readLE heap (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length)) (u8 : u 8 = b)
    (u14 : u 14 = BitVec.ofNat 64 (goal n bs.length - (n - 1)))
    (u18 : u 18 = BitVec.ofNat 64 (8 * cap)) (u26 : u 26 = BitVec.ofNat 64 (n - 1)) :
    Leads p lib ⟨if cap < goal n bs.length - (n - 1) then coreRV64ActivateStepBase + 1028#64 else
      coreRV64ActivateStepBase + 400#64, u, heap⟩ post := by
  refine leads_branch (fun short => ?_) fun fit => next u heap S b cap some less { state with
    cost := Nat.le_succ_of_le state.cost } (Nat.le_of_not_lt fit) u26 aim
  exact step_room entry room enough state (by unfold goal; omega) (by unfold goal; omega) u8 u14 u18
    fun q fin S' e state q26 same => next q fin S' e _ some less state (Nat.le_refl _)
      (q26.trans u26) (same.trans aim)

/-- The number of entries that the block has room for. -/
private theorem step_size
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u heap) :
    cap < 2 ^ 60 ∧ b + BitVec.ofNat 64 (8 * cap) - b = BitVec.ofNat 64 (8 * cap) := by
  have := state.vector.small
  unfold largeLimit at this
  exact ⟨by omega, add_sub_cancel_word _ _⟩

set_option maxRecDepth 65536 in
/-- The branch ends within the next 32 blocks, and the vector is empty. -/
private theorem step_last (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < n) (less : n < bs.length)
    (next : Listed p lib H W K A fits cell r m k V R ts x y t bs a n bound post) (u8 : u 8 = b)
    (u14 : u 14 = BitVec.ofNat 64 (goal n bs.length - (n - 1)))
    (u15 : u 15 = BitVec.ofNat 64 (goal n bs.length)) (u26 : u 26 = BitVec.ofNat 64 (n - 1)) :
    Leads p lib ⟨coreRV64ActivateStepBase + 1004#64, u, heap⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have edge := state.vector.edge
  obtain ⟨full, span⟩ := step_size state
  have need : goal n bs.length - (n - 1) ≤ 32 := by unfold goal; omega
  rv_run code' 400 1028
  rw [toNat_small (a := goal n bs.length - (n - 1)) (by omega), ite_eq_right (by
    have : (18446744073709551615#64 >>> 4 : Word).toNat = 1152921504606846975 := by decide
    omega)]
  rv_run code' 400 1028
  rw [span, word_eighth full, toNat_small (by omega), toNat_small (by omega)]
  refine leads_pause (known := fun out => Changes [(r 2 - 416#64, 8)] heap out ∧
    readLE out (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length)) ⟨by region, by rv_fact⟩
      fun out ⟨step, aim⟩ => ?_
  simp only [← Nat.not_lt, ite_not]
  exact step_emptied entry room enough (state.vary stack (step.parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)) ⟨by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩) some less next aim (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The branch has 32 more blocks, and the vector is empty. -/
private theorem step_more (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < n) (less : n < bs.length)
    (next : Listed p lib H W K A fits cell r m k V R ts x y t bs a n bound post)
    (aim : readLE heap (r 2 - 416#64) 8 = BitVec.ofNat 64 (goal n bs.length)) (u8 : u 8 = b)
    (u14 : u 14 = BitVec.ofNat 64 (goal n bs.length - (n - 1)))
    (u26 : u 26 = BitVec.ofNat 64 (n - 1)) :
    Leads p lib ⟨coreRV64ActivateStepBase + 386#64, u, heap⟩ post := by
  have ⟨host, _⟩ := state.here.saved
  have ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have edge := state.vector.edge
  obtain ⟨full, span⟩ := step_size state
  have need : goal n bs.length - (n - 1) ≤ 32 := by unfold goal; omega
  rv_run code' 400 1028
  rw [span, word_eighth full, toNat_small (by omega), toNat_small (by omega)]
  exact step_emptied entry room enough { state with regs := ⟨by rv_fact, by rv_fact, by rv_fact,
    by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩ } some less next aim (by rv_fact)
      (by rv_fact) (by rv_fact) (by rv_fact)

set_option maxRecDepth 65536 in
/-- The active chain has `n` entries. If this is the whole branch, the loop ends. Otherwise the
program empties the vector and makes room for the entries up to the height `goal n bs.length`. -/
theorem leads_stepReserve (entry : StepEntry p lib H W K A fits cell c r m k V R ts x y)
    (path : StepPath p K A m V bs a) (room : ∃ j, H.room m (j + total))
    (enough : n < bs.length → bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S u heap)
    (u26 : u 26 = BitVec.ofNat 64 (n - 1))
    (done : ∀ q, n = bs.length →
      Climbing p lib H W K A fits cell r m k V R ts x y t bs a n bound b cap xs S q heap →
        Leads p lib ⟨coreRV64ActivateStepBase + 810#64, q, heap⟩ post)
    (next : Listed p lib H W K A fits cell r m k V R ts x y t bs a n bound post) :
    Leads p lib ⟨coreRV64ActivateStepBase + 354#64, u, heap⟩ post := by
  have ⟨here, ⟨u2, u9, u21, u22, u23, u24, u25, kept⟩, _, _, vector, _, _, _⟩ :=
    state.toStepFrame
  have advanced := state.advanced
  have stack := entry.stack
  have ⟨host, _⟩ := here.saved
  have keep := host.keep
  have ⟨first, last⟩ := (⟨vector.first, vector.last⟩ : _ = _ ∧ _ = _)
  have low := advanced.low
  have high := advanced.high
  have front := path.common.some
  have short := path.short
  obtain ⟨pos, top⟩ := path.last
  obtain ⟨given, height, small⟩ := path_entry (path.branch.frozen here.run.later) top
  have shown := given.shown
  have form := (height_form small).1
  have code' := (entry.act.frozen here.run.later) .activateStep
  rv_run code' 400
  rw [form]
  refine leads_branch (fun same => ?_) fun more => ?_
  · have same := congrArg BitVec.toNat same
    rw [toNat_small (by omega), toNat_small (by omega)] at same
    exact done _ (by omega) { state with
      regs := ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
        by rv_keeps⟩ }
  have less : n < bs.length := by
    refine Nat.lt_of_le_of_ne high fun same => more ?_
    rw [same]
  replace enough := enough less
  have some : 0 < n := by omega
  have ahead : BitVec.ofNat 64 (n - 1) + 32#64 = BitVec.ofNat 64 (n + 31) := by
    rw [show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    congr 1
    omega
  rv_run code' 400
  rw [ahead, (height_form (n := n + 31) (by omega)).1, (height_form (n := n + 31) (by omega)).2,
    (height_form small).2]
  obtain ⟨far, is⟩ : ∃ far, BitVec.ofNat 64 (n + 31) = far := ⟨_, rfl⟩
  rw [is]
  refine leads_pause (known := fun out => Changes [(r 2 - 416#64, 8)] heap out ∧
    readLE out (r 2 - 416#64) 8 = far) ⟨by region, by rv_fact⟩ fun mid ⟨step, slot⟩ => ?_
  replace state := state.vary (q := u) stack (step.parts (List.forall_mem_singleton.mpr
    ⟨_, .head _, .refl⟩)) state.regs
  clear * - entry room enough state some less next u26 u2 u9 u21 u22 u23 u24 u25 kept stack small
    short slot is
  refine leads_branch (fun low => ?_) fun wide => ?_
  all_goals
    have ⟨host, _⟩ := state.here.saved
    have code' := (entry.act.frozen state.here.run.later) .activateStep
    have last := state.vector.last
  · have aim : goal n bs.length = bs.length - 1 := by unfold goal; omega
    rv_run code' 1004
    rw [height_less (by omega) (by omega), ← aim]
    refine leads_branch (fun same => ?_) fun more => ?_
    · exact step_last entry room enough (state.clear stack .refl
        ((by rv_fact : _ = _).trans same.symm) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩) some less next (by rv_fact) (by rv_fact)
            (by rv_fact) (by rv_fact)
    · rv_run code' 1004
      exact step_last entry room enough (state.clear stack (Changes.parts
        (rs := [(r 2 - 320#64, 8)]) (by region) (List.forall_mem_singleton.mpr
          ⟨_, .head _, .refl⟩)) (by rv_fact) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
            by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩) some less next (by rv_fact)
              (by rv_fact) (by rv_fact) (by rv_fact)
  · have aim : goal n bs.length = n + 31 := by unfold goal; omega
    have need : goal n bs.length - (n - 1) = 32 := by omega
    rv_run code' 386
    rw [← aim] at is
    refine leads_branch (fun same => ?_) fun more => ?_
    · exact step_more entry room enough (state.clear stack .refl
        ((by rv_fact : _ = _).trans same.symm) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩) some less next (slot.trans is.symm)
            (by rv_fact) (by rw [need]; rv_fact) (by rv_fact)
    · rv_run code' 386
      exact step_more entry room enough (state.clear stack (Changes.parts
        (rs := [(r 2 - 320#64, 8)]) (by region) (List.forall_mem_singleton.mpr
          ⟨_, .head _, .refl⟩)) (by rv_fact) ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact,
            by rv_fact, by rv_fact, by rv_fact, by rv_keeps⟩) some less next
              ((by rv_fact : _ = far).trans is.symm) (by rv_fact) (by rw [need]; rv_fact)
                (by rv_fact)

end BtcLean.Impl.ISA.RV64.Chain
