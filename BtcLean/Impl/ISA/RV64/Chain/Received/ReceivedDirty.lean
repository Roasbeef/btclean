import BtcLean.Impl.ISA.RV64.Chain.MostWork.NoteEntry
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode

/-!
  # The set of changed blocks in `ReceivedBlockTransactions` of Core on RV64

  Checked claims:
  * `leads_receivedDirty`: the function adds the block to the set of changed blocks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell chainman e : Word}
  {u : Nat → Word} {m : Memory} {t : Shape} {key : Word → Word} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- `ReceivedBlockTransactions` adds the block in S1 to the set of changed blocks of the
block store, unless the set has it already. -/
theorem leads_receivedDirty (cover : TipCover p lib H) (host : Host p lib cell m)
    (code : ChainCode p m) (stack : Owned p.readable p.writable 16 (u 2 - 4160#64, 4560))
    (taken : H.Owned m (u 2 - 4160#64) 4560)
    (set : PointersAt p H (chainman + 2176#64) t key m)
    (gap : ∀ q ∈ setParts (chainman + 2176#64) t.list, Apart (u 2 - 4160#64, 4560) q)
    (room : ∃ k, H.room m (k + 1)) (slot : readLE m (u 2 + 24#64) 8 = e)
    (u9 : u 9 = e) (u21 : u 21 = chainman) (u25 : u 25 = cell)
    (next : ∀ (v : Nat → Word) (fin : Memory) (D : Shape) (key' : Word → Word) (c : Nat),
      D = t ∧ key' = key ∧ c = 0 ∨ Extended H m t key e D key' ∧ c = 1 →
      PointersAt p H (chainman + 2176#64) D key' fin → e ∈ D.list.map key' →
      Since H [] ((u 2 - 4160#64, 4320) :: setParts (chainman + 2176#64) t.list) c m fin →
      Frozen p m fin → Copy m fin (u 2) (u 2) 144 →
      Copy m fin (u 2 + 160#64) (u 2 + 160#64) 240 →
      Keeps [2, 3, 4, 9, 20, 21, 22, 23, 24, 25, 26, 27] v u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 340#64, v, fin⟩ post) :
    Leads p lib ⟨coreRV64ReceivedBlockBase + 260#64, u, m⟩ post := by
  have ⟨slot', slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have base : 2168#64 + chainman + 8#64 = chainman + 2176#64 := by
    rw [BitVec.add_comm 2168#64, BitVec.add_assoc]; rfl
  have set1 : PointersAt p H (2168#64 + chainman + 8#64) t key m := by
    rw [base]; exact set
  have low : Part (u 2 - 4160#64, 4160) (u 2 - 4160#64, 4560) := by region
  have lowTaken : H.Owned m (u 2 - 4160#64) 4160 := used_part taken low
  have gap1 : ∀ q ∈ setParts (2168#64 + chainman + 8#64) t.list,
      Apart (u 2 - 4160#64, 4160) q := by
    rw [base]; exact fun q mem => (gap q mem).mono low
  have code' := code.chain .receivedBlock
  rv_run code'
  have small : Part (u 2 + 24#64, 8) (u 2 - 4160#64, 4560) := by region
  have shown : Shown p.readable 8 (u 2 + 24#64, 8) := by region
  have away : Apart (u 2 - 4160#64, 4160) (u 2 + 24#64, 8) := by region
  rv_call (leads_entryPlace (H := H) (t := t) (key := key) (k := e)) host code.index cover.trees
    with q m1 changes1 place
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_pause (known := fun m2 => Changes [(u 2 + 144#64, 16)] m1 m2 ∧
    Host p lib cell m2 ∧ ChainCode p m2) ⟨by region, by assumption, by assumption⟩ ?_
  intro m2 ⟨stores2, host, code⟩
  have code' := code.chain .receivedBlock
  have all12 : Changes [(u 2 - 4160#64, 4320)] m m2 :=
    (changes_parts changes1 (List.forall_mem_singleton.mpr
      ⟨_, List.mem_singleton_self _, by region⟩)).trans
      (changes_parts stores2 (List.forall_mem_singleton.mpr
        ⟨_, List.mem_singleton_self _, by region⟩))
  have whole : Part (u 2 - 4160#64, 4320) (u 2 - 4160#64, 4560) := by region
  have taken' : H.Owned m (u 2 - 4160#64) 4320 := used_part taken whole
  have step2 : Since H [] [(u 2 - 4160#64, 4320)] 0 m m2 :=
    .changes all12 (List.forall_mem_singleton.mpr taken')
  have set2 := set.since step2 (List.forall_mem_singleton.mpr fun r mem => (gap r mem).mono whole)
  have pair : Part (u 2 + 144#64, 16) (u 2 - 4160#64, 4560) := by region
  have nodes (x : Word) (mem : x ∈ t.list) : Copy m1 m2 x x 40 := changes_copy stores2
    (List.forall_mem_singleton.mpr ((gap (x, 40) (by simp [setParts, mem])).mono pair))
  refine leads_branch (fun present => ?_) fun absent => ?_
  · have found : e ∈ t.list.map key :=
      (place.resolve_right fun h => h.2.1 present).2
    have still (a : Word) (n : Nat) (one : Apart (u 2 - 4160#64, 4160) (a, n))
        (two : Apart (u 2 + 144#64, 16) (a, n)) : Copy m m2 a a n :=
      copy_keep (changes_copy changes1 (List.forall_mem_singleton.mpr one)) stores2
        (List.forall_mem_singleton.mpr two)
    have larger : Changes [(u 2 - 4160#64, 4560)] m m2 := changes_parts all12
      (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, whole⟩)
    refine next _ m2 t key 0 (.inl ⟨rfl, rfl, rfl⟩) set2 found
      (step2.parts fun r mem => ⟨r, by
        simp only [List.mem_singleton] at mem
        exact mem ▸ .head _, .refl⟩)
      (changes_frozen larger (List.forall_mem_singleton.mpr stack.write))
      (still _ _ (by region) (by region)) (still _ _ (by region) (by region)) (by rv_keeps)
  obtain ⟨q10, nonzero, missing, xs, ys, place⟩ := place.resolve_left fun h => absent h.1
  have header : 2168#64 + chainman + 8#64 = chainman + 2176#64 := base
  rw [header] at place
  have node (x : Word) (mem : x ∈ t.list) : (x, 40) ∈ setParts (chainman + 2176#64) t.list := by
    simp [setParts, mem]
  suffices grow : ∀ (w : Nat → Word) (flag : Word),
      Side t (chainman + 2176#64) (q 11) flag xs ys m2 →
      w 19 = flag → w 18 = q 11 → w 8 = chainman + 2176#64 → w 2 = u 2 → w 9 = e →
      w 21 = chainman → Keeps [2, 3, 4, 9, 20, 21, 22, 23, 24, 25, 26, 27] w u →
      Leads p lib ⟨coreRV64ReceivedBlockBase + 296#64, w, m2⟩ post by
    have associate : 2168#64 + (chainman + 8#64) = chainman + 2176#64 := by
      rw [← BitVec.add_assoc]; exact base
    have other (x : Word) (mem : x ∈ t.list) : chainman + 2176#64 ≠ x := apart_ne
      ((List.pairwise_cons.mp set2.apart).1 (x, 40) (List.mem_map_of_mem mem)) (by decide)
      (by decide)
    obtain ⟨order, small, large, free⟩ := id place
    have inside (mine : q 11 ∈ t.list) (w : Nat → Word) (flag : Word)
        (side : Side t (chainman + 2176#64) (q 11) flag xs ys m2)
        (value : (if e.toNat < (key (q 11)).toNat then 1#64 else 0#64) = flag)
        (w19 : w 19 = 1#64) (w18 : w 18 = q 11) (w8 : w 8 = chainman + 2176#64)
        (w2 : w 2 = u 2) (w9 : w 9 = e) (w21 : w 21 = chainman) (w11 : w 11 = q 11)
        (kept : Keeps [2, 3, 4, 9, 20, 21, 22, 23, 24, 25, 26, 27] w u) :
        Leads p lib ⟨coreRV64ReceivedBlockBase + 902#64, w, m2⟩ post := by
      have own := set2.own _ mine
      have name := set2.holds _ mine
      have code' := code.chain .receivedBlock
      rv_run code' 296
      rw [value]
      exact grow _ flag side (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_keeps)
    have code' := code.chain .receivedBlock
    rv_run code'
    rv_run code'
    rw [associate]
    refine leads_branch (fun top => ?_) fun below => ?_
    · have empty : t = .leaf ∧ q 11 = chainman + 2176#64 := by
        rcases free with empty | ⟨head, _⟩ | ⟨last, _⟩
        · exact empty
        · exact absurd top (other _ (by simp [order, List.mem_of_mem_head? head]))
        · exact absurd top (other _ (by simp [order, List.mem_of_getLast? last]))
      exact grow _ 1#64 (.inl ⟨rfl, .inl empty⟩) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    · rcases free with ⟨_, empty⟩ | ⟨head, free⟩ | ⟨last, free⟩
      · exact absurd empty.symm below
      · have mine := List.mem_of_mem_head? head
        have member : q 11 ∈ t.list := by simp [order, mine]
        have copy := nodes _ member
        refine inside member _ _ (.inl ⟨rfl, .inr ⟨head, by rv_fact⟩⟩)
          (ite_eq_left (large _ mine)) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
      · have mine := List.mem_of_getLast? last
        have member : q 11 ∈ t.list := by simp [order, mine]
        have copy := nodes _ member
        refine inside member _ _ (.inr ⟨rfl, last, by rv_fact⟩)
          (ite_eq_right (small _ mine).not_gt) (by rv_fact) (by rv_fact) (by rv_fact)
          (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
  intro w flag side w19 w18 w8 w2 w9 w21 kept
  have code' := code.chain .receivedBlock
  have start : Later p m2 m2 := .refl
  rv_run code'
  have taken2 := step2.owned taken
  have low2 : Part (u 2 - 4096#64, 4096) (u 2 - 4160#64, 4560) := by region
  rv_heap (leads_new (n := 40) cover.heaps (room := by
    rw [units_one (by decide)]
    exact room.imp fun _ all => step2.room _ all)) with q2 out same2 kept2 grant
  obtain ⟨a, q10'⟩ : ∃ a, q2 10 = a := ⟨_, rfl⟩
  rw [q10'] at grant
  have fresh := unused_grant grant
  have ownNode := granted_own grant
  have nonzero' : a ≠ 0#64 := grant.nonzero
  have later : Later p m2 out := start
  have code' := code.chain .receivedBlock
  rv_run code'
  refine leads_pause (known := fun m3 => Changes [(a + 32#64, 8)] out m3 ∧
    readLE m3 (a + 32#64) 8 = e ∧ Host p lib cell m3 ∧ ChainCode p m3 ∧ Later p m2 m3)
    ⟨by region, by rv_fact, by assumption, by assumption, by assumption⟩ ?_
  intro m3 ⟨stores3, value3, host, code, same3⟩
  have stack2 : H.Owned m2 (u 2 - 4096#64) 4096 := used_part taken2 low2
  have slice : Part (a + 32#64, 8) (a, 40) := by region
  have away (r : Word × Nat) (mem : r ∈ setParts (chainman + 2176#64) t.list) : Apart (a, 40) r :=
    fresh.apart (set2.used r mem)
  have header' : (chainman + 2176#64, 40) ∈ setParts (chainman + 2176#64) t.list := .head _
  have gap2 (r : Word × Nat) (mem : r ∈ setParts (chainman + 2176#64) t.list) :
      Apart (u 2 - 4096#64, 4096) r := (gap r mem).mono low2
  have grantStep : Since H [] [(u 2 - 4096#64, 4096)] 1 m2 out := .grant grant
  have nodes3 (x : Word) (mem : x ∈ t.list) : Copy m2 m3 x x 40 :=
    copy_keep (grantStep.copy (set2.used _ (node x mem))
      (List.forall_mem_singleton.mpr (gap2 _ (node x mem)))) stores3
      (List.forall_mem_singleton.mpr ((away _ (node x mem)).mono slice))
  have side3 := side_copied side place.1 nodes3
  have movable : Movable p (u 2 - 4096#64, 4096) (a :: (chainman + 2176#64) :: t.list) := by
    refine movable_cons (set2.movable gap2) (by region)
      ((fresh.apart stack2).symm.mono_right (.head (by decide))) fun b mem => ?_
    have mem : (b, 40) ∈ setParts (chainman + 2176#64) t.list := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact header'
      · exact node b mem
    exact ((away _ mem).mono (.head (by decide))).mono_right (.head (by decide))
  have tree : SetHeader m3 (chainman + 2176#64) t := (set2.since grantStep
    (List.forall_mem_singleton.mpr gap2)).tree.copied
    (changes_copy stores3 (List.forall_mem_singleton.mpr
      (((away _ header').mono slice).mono_right (.head (by decide)))))
    fun x mem => changes_copy stores3 (List.forall_mem_singleton.mpr
      (((away _ (node x mem)).mono slice).mono_right (.head (by decide))))
  rw [Side] at side3
  have order := place.1
  have object := set2.object
  have counter : 4096#64 + (chainman + 18446744073709549728#64) = chainman + 2208#64 := by
    bv_omega
  have count : Owned p.readable p.writable 8
      (4096#64 + (chainman + 18446744073709549728#64), 8) := by
    rw [counter]; region
  rv_call (leads_graft (t := t) (h := chainman + 2176#64) (x := a) (xs := xs) (ys := ys)
    cover.trees) with q3 m4 linked grown
  obtain ⟨t', tree', order'⟩ := grown
  have code' := code.chain .receivedBlock
  rv_run code' 340
  refine leads_pause (known := fun m5 =>
    Changes [(4096#64 + (chainman + 18446744073709549728#64), 8)] m4 m5 ∧ Later p m2 m5)
    ⟨by region, by assumption⟩ ?_
  intro m5 ⟨counted, same5⟩
  have place5 : 4096#64 + (chainman + 18446744073709549728#64) = chainman + 2176#64 + 32#64 := by
    rw [counter, BitVec.add_assoc]; rfl
  rw [place5] at counted
  obtain ⟨joined, total, ext⟩ := set2.grown order place.2.1 place.2.2.1 grant stores3 value3
    linked counted tree' order' stack2 gap2
  have front : Part (u 2, 144) (u 2 - 4160#64, 4560) := by region
  have back : Part (u 2 + 160#64, 240) (u 2 - 4160#64, 4560) := by region
  have kept5 (a : Word) (n : Nat) (part : Part (a, n) (u 2 - 4160#64, 4560))
      (one : Apart (u 2 - 4160#64, 4160) (a, n)) (two : Apart (u 2 + 144#64, 16) (a, n))
      (three : Apart (u 2 - 4096#64, 4096) (a, n)) : Copy m m5 a a n :=
    copy_trans (total.copy (used_part taken2 part) (List.forall_mem_cons.mpr
      ⟨three, fun r mem => ((gap r mem).mono part).symm⟩))
      (copy_keep (changes_copy changes1 (List.forall_mem_singleton.mpr one)) stores2
        (List.forall_mem_singleton.mpr two))
  have whole5 : Since H [] ((u 2 - 4160#64, 4320) :: setParts (chainman + 2176#64) t.list) 1 m m5 :=
    (step2.parts (T := (u 2 - 4160#64, 4320) :: setParts (chainman + 2176#64) t.list)
      fun r mem => ⟨r, by
        simp only [List.mem_singleton] at mem
        exact mem ▸ .head _, .refl⟩).trans total (by simp) (List.forall_mem_cons.mpr
          ⟨.inl ⟨_, .head _, by region⟩, fun r mem => .inl ⟨r, .tail _ mem, .refl⟩⟩)
  refine next _ m5 t' _ 1 (.inr ⟨ext.since step2, rfl⟩) joined (ext.1.mem_iff.mpr (.head _))
    whole5 ?_ (kept5 _ _ front (by region) (by region) (by region))
    (kept5 _ _ back (by region) (by region) (by region)) (by rv_keeps)
  have larger : Changes [(u 2 - 4160#64, 4560)] m m2 := changes_parts all12
    (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, whole⟩)
  exact (changes_frozen larger (List.forall_mem_singleton.mpr stack.write)).trans same5

end BtcLean.Impl.ISA.RV64.Chain
