import BtcLean.Impl.ISA.RV64.Chain.Step.StepReserve
import BtcLean.Impl.ISA.X86.Chain.Step.StepBlocks
import BtcLean.Impl.ISA.X86.Chain.Step.StepFirst

/-!
  # The room for the next blocks in a step of Core's chain activation on x86-64

  The program connects the blocks of the branch in groups of at most 32 blocks. It lists the
  entries of a group in a vector first.

  Checked claims:
  * `leads_stepReserve`: the program empties the vector and makes room for the entries of the next
    group. If the active chain has the whole branch, the program leaves the loop.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs t x y b : Word}
  {a c k n cap bound need total : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}
  {V : ChainView} {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint}
  {post : State → Prop}

/-- Two heights are equal if their registers are equal. -/
theorem height_same {i j : Nat} (one : i < 2 ^ 31) (two : j < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.setWidth 32 (BitVec.ofNat 64 j) ↔ i = j := by
  refine ⟨fun same => ?_, fun same => by rw [same]⟩
  have := congrArg BitVec.toNat same
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  omega

/-- The value of a register with a height as an integer. -/
theorem height_int {i : Nat} (small : i < 2 ^ 31) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toInt = i := by
  have value : (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toNat = i := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]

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
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 j) -
      BitVec.setWidth 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_sub_cancel_left, ← (height_form (n := d) (by omega)).1, BitVec.ofNat_add]
  congr 1
  generalize BitVec.ofNat 64 d = w
  generalize BitVec.ofNat 64 i = v
  bv_decide

set_option maxRecDepth 65536 in
/-- The program stores the pointers to the new block `e`. -/
private theorem step_stored {e : Word} {S' : StepPoint} {mid : Memory} {v : Nat → Word}
    (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S u mid)
    (copies : ∀ s ∈ lastParts r, Copy mid heap s.1 s.1 s.2)
    (here : StepHere p lib H W K A fs r m V R ts x y S' heap)
    (same : S'.stage = S.stage ∧ S'.view = S.view ∧ S'.mode = S.mode ∧ S'.code = S.code ∧
      S'.flag = S.flag)
    (blocks : S'.blocks = [(e, 8 * need)]) (cost : S'.cost ≤ bound + 1)
    (own : Owned (reads p) (writes p) 16 (e, 8 * need)) (nonzero : e ≠ 0#64)
    (live : H.block heap e (8 * need)) (some : 0 < need) (small : need ≤ 32)
    (regs : StepRegs K r t v) (v13 : v 13 = 0#64) (v1 : v 1 = e)
    (size : readLE heap (r 4 - 392#64) 8 = BitVec.ofNat 64 (8 * need))
    (next : ∀ q g out S' e, Climbing p lib H W K A fits fs r m k V R ts x y t bs a n (bound + 1)
      e need [] S' q out → q 14 = v 14 → readLE out (r 4 - 320#64) 4 = readLE heap (r 4 - 320#64) 4 →
        Leads p lib ⟨coreAMD64ActivateStepBase + 625#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1757#64, v, g, heap, fs⟩ post := by
  have stack := entry.stack
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := here.saved
  have ⟨v4, v5, v15, df⟩ := regs
  have code' := (entry.act.frozen here.run.later) .activateStep
  x_run code' 625
  refine leads_pause (known := fun out => Changes [(r 4 - 280#64, 24)] heap out ∧
    readLE out (r 4 - 280#64) 8 = e ∧ readLE out (r 4 - 272#64) 8 = e ∧
      readLE out (r 4 - 264#64) 8 = e + BitVec.ofNat 64 (8 * need) ∧
        readLE out (r 4 - 320#64) 4 = readLE heap (r 4 - 320#64) 4)
    ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩
      fun out ⟨step, first, last, edge, slot⟩ => ?_
  have inside : Part (r 4 - 280#64, 24) (slotPart r) := by region
  have here' := here.stored stack step (List.forall_mem_singleton.mpr (.inl inside))
  have taken := used_part (here'.run.own (slotPart r) (by simp)).1 inside
  have off : Apart (slotPart r) (e, 8 * need) := by
    have := (List.pairwise_append.mp here.off).2.2 (e, 8 * need) (by simp [blocks]) (slotPart r)
      (by simp)
    exact this.symm
  have since : Since H [] [(r 4 - 280#64, 24)] 0 heap out := .changes step
    (List.forall_mem_singleton.mpr (used_part (here.run.own (slotPart r) (by simp)).1 inside))
  have last' : readLE out (r 4 - 280#64 + 8#64) 8 =
      e + BitVec.ofNat 64 (8 * ([] : List Word).length) := by
    rw [List.length_nil]
    x_fact
  have away : ∀ s ∈ lastParts r, Apart (r 4 - 280#64, 24) s := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region, by region⟩
  refine next _ _ out S' e (state.renew here' same (fun s mem => copy_trans (changes_copy step
    (List.forall_mem_singleton.mpr (away s mem))) (copies s mem))
      ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ ⟨(by region : Owned (reads p) (writes p) 8 _),
        taken, first, last', by x_fact, Nat.zero_le _, by unfold largeLimit; omega,
          ⟨⟨?_, own.read⟩, own.write⟩, .inr ⟨some, nonzero, since.blocks _ _ (by omega) nonzero live
            (by simp)⟩, off.mono inside, fun i e item => by simp at item⟩ ?_ cost) (by x_fact) slot
  · have := own.aligned
    dsimp only at this ⊢
    omega
  · rw [blocks, vectorBlocks, ite_eq_right (by omega)]

/-- A function that keeps the slots of the program keeps the variables behind them. -/
private theorem step_slots {mid : Memory} (copy : Copy mid heap (r 4 - 392#64) (r 4 - 392#64) 144) :
    ∀ s ∈ lastParts r, Copy mid heap s.1 s.1 s.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨copy_part copy (by region : Part (r 4 - 376#64, 32) (r 4 - 392#64, 144)),
    copy_part copy (by region : Part (r 4 - 328#64, 8) (r 4 - 392#64, 144)),
    copy_part copy (by region : Part (r 4 - 313#64, 1) (r 4 - 392#64, 144)),
    copy_part copy (by region : Part (r 4 - 304#64, 8) (r 4 - 392#64, 144))⟩

/-- The program keeps the pointer to the new block in a slot during a call. -/
private theorem step_aside {mid : Memory}
    (step : Changes [(r 4 - 344#64, 8), (r 4 - 400#64, 8)] mid heap) :
    ∀ s ∈ lastParts r, Copy mid heap s.1 s.1 s.2 := by
  intro s mem
  refine changes_copy step ?_
  revert s mem
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨⟨by region, by region⟩, ⟨by region, by region⟩, ⟨by region, by region⟩,
    ⟨by region, by region⟩⟩

/-- The changes of a store and of the return address of a call. -/
private theorem brief_two {i j : Word × Nat} {mid : Memory} (step : Changes [i, j] mid heap)
    (one : i ∈ briefParts r) (two : j ∈ briefParts r) : Changes (briefParts r) mid heap :=
  step.mono (by simp only [List.mem_cons, List.not_mem_nil, or_false] at one two ⊢; rintro a (rfl | rfl) <;> assumption)

set_option maxRecDepth 65536 in
/-- The program requests a block for `need` entries, and it returns the old one. -/
private theorem step_room (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < need) (small : need ≤ 32) (u0 : u 0 = BitVec.ofNat 64 need) (u3 : u 3 = b)
    (u12 : u 12 = BitVec.ofNat 64 (8 * cap))
    (next : ∀ q g out S' e, Climbing p lib H W K A fits fs r m k V R ts x y t bs a n (bound + 1)
      e need [] S' q out → q 14 = u 14 → readLE out (r 4 - 320#64) 4 = readLE heap (r 4 - 320#64) 4 →
          Leads p lib ⟨coreAMD64ActivateStepBase + 625#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1720#64, u, g, heap, fs⟩ post := by
  have ⟨u4, u5, u15, df⟩ := state.regs
  have vector := state.vector
  have stack := entry.stack
  have cover := entry.cover
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := state.here.saved
  have last := vector.last
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code'
  rw [word_eight, List.length_nil, Nat.mul_zero, BitVec.add_zero, BitVec.sub_self]
  refine leads_pause (known := fun e => Changes [(r 4 - 392#64, 8), (r 4 - 400#64, 8)] heap e ∧
    readLE e (r 4 - 400#64) 8 = 4309344#64 ∧
      readLE e (r 4 - 392#64) 8 = BitVec.ofNat 64 (8 * need) ∧
        readLE e (r 4 - 320#64) 4 = readLE heap (r 4 - 320#64) 4)
          ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro e0 ⟨step, ret, size, slot⟩
  replace state := state.vary (q := u) stack (brief_two step (by simp) (by simp)) state.regs
  clear vector last step code'
  have ⟨here, _, _, vector, blocks, cost, _⟩ := state.toStepFrame
  have used := here.run.node.owned _ (.head _)
  have low : Part (r 4 + 18446744073709547120#64, 4096) (stepStack r) := by region
  have one : units (8 * need) = 1 := units_one (by omega)
  x_heap (leads_new (n := 8 * need) cover.heaps (some := by omega)
    (small := by unfold largeLimit; omega) (room := by
      obtain ⟨j, all⟩ := room
      refine here.run.left ⟨j + (total - (S.cost + 1)), ?_⟩
      rwa [one, show j + (total - (S.cost + 1)) + (S.cost + 1) = j + total by omega]))
        with q out same kept' grant
  obtain ⟨e, q0⟩ : ∃ e, q 0 = e := ⟨_, rfl⟩
  rw [q0] at grant
  have own := granted_own grant
  have here' := here.grant grant same (List.forall_mem_singleton.mpr low)
  have slots : Copy e0 out (r 4 - 392#64) (r 4 - 392#64) 144 := keeps_copy kept'
    (here.run.own (slotPart r) (by simp)).1 (List.forall_mem_singleton.mpr (by region))
  have code' := (entry.act.frozen here'.run.later) .activateStep
  x_run code'
  x_run code' 1757 1809
  rcases vector.live with ⟨rfl, zero⟩ | ⟨pos, real, live⟩
  · rw [ite_eq_left zero]
    exact step_stored entry state (step_slots slots) here' ⟨rfl, rfl, rfl, rfl, rfl⟩
      (congrArg _ blocks) (Nat.add_le_add cost one.le) own grant.nonzero grant.live some small
        ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ (by x_fact) (by x_fact) (by x_fact)
          fun q g out S' e state q14 same => next q g out S' e state (q14.trans (by x_fact))
            (same.trans (.trans (by x_fact) slot))
  · rw [ite_eq_right real]
    have mine : S.blocks = [(b, 8 * cap)] := by rw [blocks, vectorBlocks, ite_eq_right pos.ne']
    have limit := vector.small
    unfold largeLimit at limit
    x_run code'
    refine leads_pause (known := fun fin => Changes [(r 4 - 344#64, 8), (r 4 - 400#64, 8)] out fin ∧
      readLE fin (r 4 - 400#64) 8 = 4309425#64 ∧ readLE fin (r 4 - 344#64) 8 = e ∧
        readLE fin (r 4 - 392#64) 8 = BitVec.ofNat 64 (8 * need) ∧
          readLE fin (r 4 - 320#64) 4 = readLE out (r 4 - 320#64) 4)
      ⟨by region, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
    rintro e1 ⟨step, ret', place, size', slot'⟩
    have inside : ∀ s ∈ [(r 4 - 344#64, 8), (r 4 - 400#64, 8)], Part s (slotPart r) ∨
        Part s (stepStack r) := List.forall_mem_cons.mpr
      ⟨.inl (by region), List.forall_mem_singleton.mpr (.inr (by region))⟩
    have taken : ∀ s ∈ [(r 4 - 344#64, 8), (r 4 - 400#64, 8)], H.Owned out s.1 s.2 :=
      fun s mem => (inside s mem).elim (used_part (here'.run.own (slotPart r) (by simp)).1)
        (used_part (here'.run.node.owned _ (.head _)))
    have since : Since H [] [(r 4 - 344#64, 8), (r 4 - 400#64, 8)] 0 out e1 := .changes step taken
    have held := here'.stored entry.stack step inside
    x_heap (leads_delete (n := 8 * cap) cover.heaps (small := by omega)
      (block := since.blocks _ _ (by omega) real (grant.blocks _ _ live) (by simp)))
        with v fin same' kept' release
    have newer := held.release (new := [(e, 8 * need)]) (.release release) same'
      (List.forall_mem_singleton.mpr low) (List.forall_mem_singleton.mpr (by dsimp only; omega))
        (by simp [mine]) (by simp [mine]) (by
          have := (List.pairwise_cons.mp here'.off).1 (b, 8 * cap) (by simp [mine])
          simpa using this.symm)
    have other := apart_ne ((unused_grant grant).apart (Heap.block_owned live)) (by omega)
      (by omega)
    have slots' : Copy e1 fin (r 4 - 392#64) (r 4 - 392#64) 144 := keeps_copy kept'
      (held.run.own (slotPart r) (by simp)).1 (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((List.pairwise_append.mp here.off).2.2 (b, 8 * cap) (by simp [mine]) (slotPart r)
          (by simp)), by region⟩)
    have code' := (entry.act.frozen newer.run.later) .activateStep
    x_run code' 1757
    exact step_stored entry state (fun s mem => copy_trans (step_slots slots' s mem) (copy_trans
      (step_aside step s mem) (step_slots slots s mem))) newer ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
        (Nat.add_le_add cost one.le) own grant.nonzero (release.blocks _ _ (since.blocks _ _
          (by omega) grant.nonzero grant.live (by simp)) other) some small ⟨by x_fact, by x_fact,
            by x_fact, by x_fact⟩ (by x_fact) (by x_fact) (by x_fact) fun q g out S' e state q14
              same => next q g out S' e state (q14.trans (by x_fact)) (same.trans (.trans (by x_fact)
                (slot'.trans (.trans (by x_fact) slot))))

/-- The program goes on with an empty list that has room for the entries up to the height
`goal n bs.length`. -/
def Listed (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a n bound : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S' e d, 0 < n → n < bs.length → Climbing p lib H W K A fits fs r m k V R ts x y t bs a n
    (bound + 1) e d [] S' q out → goal n bs.length - (n - 1) ≤ d → q 14 = BitVec.ofNat 64 (n - 1) →
      readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length) →
        Leads p lib ⟨coreAMD64ActivateStepBase + 625#64, q, g, out, fs⟩ post

set_option maxRecDepth 65536 in
/-- The vector is empty. The block is too short, or there is room. -/
private theorem step_emptied (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < n) (less : n < bs.length)
    (next : Listed p lib H W K A fits fs r m k V R ts x y t bs a n bound post)
    (aim : readLE heap (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length)) (u3 : u 3 = b)
    (u0 : u 0 = BitVec.ofNat 64 (goal n bs.length - (n - 1)))
    (u14 : u 14 = BitVec.ofNat 64 (n - 1)) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 598#64, u, g, heap, fs⟩ post := by
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := state.here.saved
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have edge := state.vector.edge
  have small := state.vector.small
  unfold largeLimit at small
  have need : goal n bs.length - (n - 1) ≤ 32 := by unfold goal; omega
  x_run code' 625 1720
  rw [add_sub_cancel_word, word_eighth (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun short => ?_) fun fit => next _ _ heap S b cap some less { state with
    regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
    cost := Nat.le_succ_of_le state.cost } (Nat.le_of_not_lt fit) (by x_fact) aim
  exact step_room entry room enough { state with
    regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } (by unfold goal; omega) need (by x_fact)
      (by x_fact) (by x_fact) fun q g fin S' e state q14 same => next q g fin S' e _ some less state
        (Nat.le_refl _) (q14.trans (by x_fact)) (same.trans aim)

/-- A small number has no high bits. -/
private theorem word_low (small : n < 2 ^ 60) : BitVec.ofNat 64 n >>> 60 = 0#64 := by
  have low : BitVec.ofNat 64 n < 1152921504606846976#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

set_option maxRecDepth 65536 in
/-- The branch ends within the next 32 blocks, and the vector is empty. -/
private theorem step_last (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < n) (less : n < bs.length)
    (next : Listed p lib H W K A fits fs r m k V R ts x y t bs a n bound post)
    (aim : readLE heap (r 4 - 320#64) 4 = BitVec.ofNat 64 (goal n bs.length)) (u3 : u 3 = b)
    (u0 : u 0 = BitVec.ofNat 64 (goal n bs.length - (n - 1)))
    (u14 : u 14 = BitVec.ofNat 64 (n - 1)) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1691#64, u, g, heap, fs⟩ post := by
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := state.here.saved
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have need : goal n bs.length - (n - 1) ≤ 32 := by unfold goal; omega
  x_run code' 598 1704
  rw [word_low (by omega), ite_eq_left rfl]
  exact step_emptied entry room enough { state with
    regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } some less next aim (by x_fact) (by x_fact)
      (by x_fact)

set_option maxRecDepth 65536 in
/-- The branch has 32 more blocks, and the vector is empty. -/
private theorem step_more (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (room : ∃ j, H.room m (j + total)) (enough : bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap [] S u heap)
    (some : 0 < n) (less : n < bs.length) (far : n + 31 ≤ bs.length - 1) (short : n + 31 < 2 ^ 31)
    (next : Listed p lib H W K A fits fs r m k V R ts x y t bs a n bound post) (u3 : u 3 = b)
    (u0 : u 0 = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (n + 31))))
    (u14 : u 14 = BitVec.ofNat 64 (n - 1)) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 589#64, u, g, heap, fs⟩ post := by
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := state.here.saved
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have aim : goal n bs.length = n + 31 := by unfold goal; omega
  have need : goal n bs.length - (n - 1) = 32 := by omega
  rw [height_word short] at u0
  x_run code' 598
  refine leads_pause (known := fun out => Changes [(r 4 - 320#64, 4)] heap out ∧
    readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 (n + 31))
      ⟨by region, by x_fact; simp only [BitVec.ushiftRight_zero, height_word short]⟩ fun out ⟨step, slot⟩ => ?_
  exact step_emptied entry room enough (state.vary stack (step.parts
    (List.forall_mem_singleton.mpr ⟨_, by simp, .refl⟩)) ⟨by x_fact, by x_fact, by x_fact,
      by x_fact⟩) some less next (slot.trans (by rw [aim])) (by x_fact) (by rw [need]; x_fact)
        (by x_fact)

set_option maxRecDepth 65536 in
/-- The active chain has `n` entries. If this is the whole branch, the loop ends. Otherwise the
program empties the vector and makes room for the entries up to the height `goal n bs.length`. -/
theorem leads_stepReserve (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (room : ∃ j, H.room m (j + total))
    (enough : n < bs.length → bound + 1 ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u heap)
    (u14 : u 14 = BitVec.ofNat 64 (n - 1))
    (done : ∀ q g out, n = bs.length →
      Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post)
    (next : Listed p lib H W K A fits fs r m k V R ts x y t bs a n bound post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, u, g, heap, fs⟩ post := by
  have here := state.here
  have ⟨u4, u5, u15, df⟩ := state.regs
  have vector := state.vector
  have ⟨z, ⟨s1, s2, s3, s4, s5⟩, pool, _⟩ := state.vars
  have advanced := state.advanced
  have stack := entry.stack
  have ⟨⟨guard, guardFixed, keep, bytes, null⟩, _⟩ := here.saved
  have ⟨first, last⟩ := (⟨vector.first, vector.last⟩ : _ = _ ∧ _ = _)
  have low := advanced.low
  have high := advanced.high
  have front := path.common.some
  have short := path.short
  obtain ⟨pos, top⟩ := path.last
  obtain ⟨given, height, small⟩ := path_entry (path.branch.frozen here.run.later) top
  have shown : Shown (reads p) 8 (A.most, 28) := given.shown
  have code' := (entry.act.frozen here.run.later) .activateStep
  x_run code' 553 1404
  rw [height_word small]
  refine leads_pause (known := fun out => Changes [(r 4 - 320#64, 4)] heap out ∧
    readLE out (r 4 - 320#64) 4 = BitVec.ofNat 64 (bs.length - 1))
      ⟨by region, by x_fact; exact height_word small⟩ fun mid ⟨step, slot⟩ => ?_
  replace state := state.vary (q := u) stack (step.parts (List.forall_mem_singleton.mpr
    ⟨_, by simp, .refl⟩)) state.regs
  clear shown height given first last here vector s1 s2 s3 s4 s5 pool step code'
  refine leads_branch (fun same => ?_) fun more => ?_
  · have same := (height_same small (by omega)).mp same
    exact done _ _ mid (by omega) { state with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ }
  have less : n < bs.length := by
    refine Nat.lt_of_le_of_ne high fun same => more ?_
    rw [same]
  replace enough := enough less
  have some : 0 < n := by omega
  have ahead : BitVec.ofNat 64 (n - 1) + 32#64 = BitVec.ofNat 64 (n + 31) := by
    rw [show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    congr 1
    omega
  have vector := state.vector
  have ⟨first, last⟩ := (⟨vector.first, vector.last⟩ : _ = _ ∧ _ = _)
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  x_run code' 579 1672
  rw [height_int small, ahead, height_int (by omega)]
  refine leads_branch (fun low => ?_) fun wide => ?_
  · have aim : goal n bs.length = bs.length - 1 := by unfold goal; omega
    x_run code' 1691
    rw [height_less (by omega) (by omega), ← aim]
    refine leads_branch (fun same => ?_) fun more => ?_
    · exact step_last entry room enough (state.clear stack .refl
        ((by x_fact : _ = _).trans same)
        ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩) some less next (slot.trans (by rw [aim]))
          (by x_fact) (by x_fact) (by x_fact)
    · x_run code' 1691
      exact step_last entry room enough (state.clear stack (Changes.parts
        (rs := [(r 4 - 272#64, 8)]) (by region) (List.forall_mem_singleton.mpr
          ⟨_, .head _, .refl⟩)) (by x_fact) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩) some less
            next (.trans (by x_fact) (slot.trans (by rw [aim]))) (by x_fact) (by x_fact) (by x_fact)
  · x_run code' 589
    refine leads_branch (fun same => ?_) fun more => ?_
    · exact step_more entry room enough (state.clear stack .refl
        ((by x_fact : _ = _).trans same) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩) some less
          (by omega) (by omega) next (by x_fact) (by x_fact) (by x_fact)
    · x_run code' 589
      exact step_more entry room enough (state.clear stack (Changes.parts
        (rs := [(r 4 - 272#64, 8)]) (by region) (List.forall_mem_singleton.mpr
          ⟨_, .head _, .refl⟩)) (by x_fact) ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩) some less
            (by omega) (by omega) next (by x_fact) (by x_fact) (by x_fact)

end BtcLean.Impl.ISA.X86.Chain
