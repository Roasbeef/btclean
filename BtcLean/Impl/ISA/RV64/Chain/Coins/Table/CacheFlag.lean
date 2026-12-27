import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCount

/-!
# New flags of an entry of a coin cache

`CCoinsCacheEntry::AddFlags` sets a flag of an entry. An entry without a flag becomes the last
member of the ring of the changed entries first.

Checked claims:

* `CacheAt.reflagged`: the cache after a change of the flags of an entry that is in the ring.
* `CacheAt.unringed`, `CacheAt.node_ring`, `CacheAt.tail`: an entry without a flag is apart from
  the ring.
* `CacheAt.flagged`: the cache after the first flag of an entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {x : Entry}
  {xs ys : List Entry} {F T : List (Word × Nat)} {R : Memory → Nat → Prop} {k : Nat}
  {dirty fresh : Bool} {m heap : Memory}

/-- An entry with other flags. -/
abbrev Entry.flagged (x : Entry) (dirty fresh : Bool) : Entry :=
  { x with dirty := dirty, fresh := fresh }

/-- A property of an entry of the list, or of the entry `x`. -/
theorem exists_middle {P : Entry → Prop} :
    (∃ e ∈ xs ++ x :: ys, P e) ↔ (∃ e ∈ xs ++ ys, P e) ∨ P x := by
  simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
  rw [or_assoc, or_comm (a := P x)]

/-- The coin survives a step that is apart from its bytes. -/
theorem EntryCoin.through (h : EntryCoin p H x m) (own : H.Owned m x.node 120)
    (step : Through H R F T k m heap) (one : ∀ q ∈ F ++ T, Apart q (x.node + 72#64, 48))
    (two : ∀ b ∈ x.blocks, ∀ q ∈ F ++ T, Apart q b) : EntryCoin p H x heap := by
  have copy := step.copy (taken_part own (show Part (x.node + 72#64, 48) (x.node, 120) by region))
    one
  unfold EntryCoin at h ⊢
  split at h
  · exact h.imp id fun ⟨value, size⟩ => ⟨by rv_fact, by rv_fact⟩
  · rename_i c some
    refine h.through step one fun b mem => two b ?_
    rw [Entry.blocks, some]
    exact mem

/-- The changes of the flags leave the coin alone. -/
theorem CacheAt.flag_coin (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (step : Through H R [] T k m heap) (range : ∀ q ∈ T, Part q (x.node + 64#64, 1) ∨
      ∃ z ∈ (v + 256#64) :: (s.ring ++ [x.node + 8#64]), Part q (z + 40#64, 16)) :
    EntryCoin p H (x.flagged dirty fresh) heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have entry := h.entries x at_
  have inner (d : Entry) : Part (d.node + 48#64, 16) d.range := part_slice (o := 48) (by omega)
  have coin : Part (x.node + 72#64, 48) x.range := part_slice (o := 72) (by omega)
  have place : ∀ q ∈ T, Part q (x.node + 64#64, 1) ∨ Part q (v + 296#64, 16) ∨
      ∃ d ∈ s.entries, Part q (d.node + 48#64, 16) := fun q mem => by
    rcases range q mem with here | ⟨z, member, here⟩
    · exact .inl here
    · rw [← List.cons_append, List.mem_append, List.mem_singleton] at member
      rcases member with member | rfl
      · rcases h.member_part member with eq | ⟨d, inside, -, eq⟩ <;> rw [eq] at here
        · exact .inr (.inl here)
        · exact .inr (.inr ⟨d, inside, here⟩)
      · exact .inr (.inr ⟨x, at_, by rwa [BitVec.add_assoc] at here⟩)
  have same : EntryCoin p H x heap := by
    refine entry.coin.through entry.taken step (fun q mem => ?_) fun b inside q mem => ?_
    · rcases place q mem with here | here | ⟨d, inside, here⟩
      · exact Apart.mono (by region) here
      · exact (((h.node_object at_).mono (part_slice (o := 296) (by omega))).mono here).mono_right
          coin
      · by_cases eq : d.node = x.node
        · rw [eq] at here
          exact Apart.mono (by region) here
        · exact ((h.entries_apart inside at_ eq).mono (here.trans (inner d))).mono_right coin
    · have off := h.script_off at_ inside
      have cell (d : Entry) (mem : d ∈ s.entries) : Apart d.range b :=
        (h.pooled.off (CacheShape.range_mem mem) fun f at_ => (off f (.tail _
          (List.mem_append_left _ at_))).symm).symm
      rcases place q mem with here | here | ⟨d, inside, here⟩
      · exact (cell x at_).mono (here.trans (part_slice (o := 64) (by omega)))
      · exact (off _ (.head _)).mono (here.trans (part_slice (o := 296) (by omega)))
      · exact (cell d inside).mono (here.trans (inner d))
  exact same

/-- The entry `x` had a flag. The changes are those of its flags. -/
theorem CacheAt.reflagged (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (had : x.dirty = true ∨ x.fresh = true) (flag : dirty = true ∨ fresh = true)
    (changes : Changes [(x.node + 64#64, 1)] m heap)
    (now : readLE heap (x.node + 64#64) 1 = (x.flagged dirty fresh).flags) :
    CacheAt p H v (s.renewed (xs ++ x.flagged dirty fresh :: ys) s.ring) heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have since := Since.changes (H := H) changes (List.forall_mem_singleton.mpr
    (taken_part (h.entries x at_).taken (part_slice (o := 64) (by omega))))
  have gap : Apart (x.node + 64#64, 1) (x.node + 48#64, 16) := by region
  have part : Part (x.node + 64#64, 1) x.range := part_slice (o := 64) (by omega)
  have member (z : Word) (mem : z ∈ (v + 256#64) :: s.ring) :
      Copy m heap (z + 40#64) (z + 40#64) 16 := by
    refine changes_copy changes (List.forall_mem_singleton.mpr ?_)
    rcases h.member_part mem with eq | ⟨d, inside, -, eq⟩ <;> rw [eq]
    · exact ((h.node_object at_).symm.mono part).mono_right (part_slice (o := 296) (by omega))
    · by_cases eq : d.node = x.node
      · rwa [eq]
      · exact ((h.entries_apart at_ inside (Ne.symm eq)).mono part).mono_right
          (part_slice (o := 48) (by omega))
  refine h.renewed (F := []) order since.plain (by simp) (List.forall_mem_singleton.mpr
    (.inr (.inr (.inr (.inl (by region)))))) rfl rfl now
    (h.flag_coin order since.plain (List.forall_mem_singleton.mpr (.inl .refl)))
    (h.blocks_off (e := x) order) ?_ h.once fun q => ?_
  · refine h.ring.same (fun z mem => read_copied ?_) fun z mem => read_copied ?_
    · have := copy_slice (member z mem) (o := 8) (k := 8) (by omega)
      rwa [BitVec.add_assoc] at this
    · exact copy_head (member z (by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        exact mem.symm)) (by omega)
  · rw [h.ringed, order]
    simp only [exists_middle, had, flag]

/-- The last member of the ring, or the object. -/
theorem CacheShape.tail_mem (s : CacheShape) (v : Word) :
    s.ring.getLastD (v + 256#64) ∈ (v + 256#64) :: s.ring := by
  rcases List.eq_nil_or_concat s.ring with eq | ⟨zs, z, eq⟩ <;> rw [eq] <;> simp

/-- An entry without a flag is not in the ring. -/
theorem CacheAt.unringed (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (plain : x.dirty = false ∧ x.fresh = false) : x.node + 8#64 ∉ s.ring := by
  have mine : ∀ d ∈ s.entries, d.node = x.node → d.dirty = false ∧ d.fresh = false := by
    intro d mem eq
    have once := h.nodes_once
    rw [CacheShape.nodes, order, List.map_append, List.map_cons, List.nodup_middle,
      List.nodup_cons, ← List.map_append] at once
    rw [order, List.mem_append, List.mem_cons] at mem
    rcases mem with mem | rfl | mem
    · exact absurd (eq ▸ List.mem_map_of_mem (List.mem_append_left ys mem)) once.1
    · exact plain
    · exact absurd (eq ▸ List.mem_map_of_mem (List.mem_append_right xs mem)) once.1
  intro mem
  obtain ⟨d, inside, had, eq⟩ := (h.ringed _).mp mem
  have := mine d inside ((BitVec.add_left_inj _).mp eq).symm
  simp [this] at had

/-- Its node is apart from the pointers of the ring. -/
theorem CacheAt.node_ring (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (plain : x.dirty = false ∧ x.fresh = false) {z : Word} (mem : z ∈ (v + 256#64) :: s.ring) :
    Apart x.range (z + 40#64, 16) := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have new := h.unringed order plain
  rcases h.member_part mem with eq | ⟨d, inside, eq', eq⟩ <;> rw [eq]
  · exact (h.node_object at_).symm.mono_right (part_slice (o := 296) (by omega))
  · by_cases same : d.node = x.node
    · refine absurd ?_ new
      rcases List.mem_cons.mp mem with here | here
      · have := (h.node_object inside).mono_right (part_slice (a := d.node) (o := 8) (k := 8)
          (by omega))
        exact absurd (here.symm.trans eq') (apart_ne (this.mono (part_slice (o := 256) (k := 8)
          (by omega))) (by decide) (by decide))
      · rwa [eq', same] at here
    · exact (h.entries_apart at_ inside (Ne.symm same)).mono_right (part_slice (o := 48)
        (by omega))

/-- The object holds the address of the last member. The pointer of this member is apart from the
entry `x`, which is not in the ring. -/
theorem CacheAt.tail (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (plain : x.dirty = false ∧ x.fresh = false) :
    readLE m (v + 296#64) 8 = s.ring.getLastD (v + 256#64) ∧
      Owned p.readable p.writable 8 (s.ring.getLastD (v + 256#64) + 48#64, 8) ∧
      Apart (x.node, 120) (s.ring.getLastD (v + 256#64) + 48#64, 8) ∧
      Apart (v + 296#64, 8) (s.ring.getLastD (v + 256#64) + 48#64, 8) := by
  have tail := s.tail_mem v
  have low := h.ring.end.1
  have gap := h.next_apart (.head _) tail
  have own := h.member_own tail
  have part : Part (s.ring.getLastD (v + 256#64) + 48#64, 8)
      (s.ring.getLastD (v + 256#64) + 40#64, 16) := by region
  rw [lastLink, BitVec.add_assoc] at low
  rw [BitVec.add_assoc] at gap
  exact ⟨low, by region, (h.node_ring order plain tail).mono_right part, gap⟩

/-- The entry `x` had no flag. It becomes the last member of the ring. -/
theorem CacheAt.flagged (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (plain : x.dirty = false ∧ x.fresh = false) (flag : dirty = true ∨ fresh = true)
    (changes : Changes [(x.node + 64#64, 1), (x.node + 48#64, 16), (v + 296#64, 8),
      (s.ring.getLastD (v + 256#64) + 48#64, 8)] m heap)
    (now : readLE heap (x.node + 64#64) 1 = (x.flagged dirty fresh).flags)
    (back : readLE heap (x.node + 48#64) 8 = s.ring.getLastD (v + 256#64))
    (next : readLE heap (x.node + 56#64) 8 = v + 256#64)
    (low : readLE heap (v + 296#64) 8 = x.node + 8#64)
    (here : readLE heap (s.ring.getLastD (v + 256#64) + 48#64) 8 = x.node + 8#64) :
    CacheAt p H v (s.renewed (xs ++ x.flagged dirty fresh :: ys) (s.ring ++ [x.node + 8#64]))
      heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have entry := h.entries x at_
  have own := entry.own
  have object := h.object
  have new := h.unringed order plain
  have tail := s.tail_mem v
  have sentinel : (v + 256#64) ∈ (v + 256#64) :: s.ring := .head _
  have part : Part (x.node + 64#64, 1) x.range := part_slice (o := 64) (by omega)
  have links : Part (x.node + 48#64, 16) x.range := part_slice (o := 48) (by omega)
  have tailPart : Part (s.ring.getLastD (v + 256#64) + 48#64, 8)
      (s.ring.getLastD (v + 256#64) + 40#64, 16) := by region
  have since := Since.changes (H := H) changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨taken_part entry.taken part, taken_part entry.taken links,
      taken_part h.taken (part_slice (o := 296) (by omega)), ?_⟩
    refine taken_part ?_ tailPart
    rcases h.member_part tail with eq | ⟨d, inside, -, eq⟩
    · exact (Prod.mk.inj eq).1 ▸ taken_part h.taken (part_slice (o := 296) (by omega))
    · exact (Prod.mk.inj eq).1 ▸ taken_part (h.entries d inside).taken
        (part_slice (o := 48) (by omega)))
  have cell (z : Word) (mem : z ∈ (v + 256#64) :: s.ring) : Apart x.range (z + 40#64, 16) :=
    h.node_ring order plain mem
  have nexts (z : Word) (mem : z ∈ (v + 256#64) :: s.ring)
      (ne : z ≠ s.ring.getLastD (v + 256#64)) : nextLink heap z = nextLink m z := by
    have right : Part (z + 48#64, 8) (z + 40#64, 16) := by region
    refine read_copied (changes_copy changes ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨((cell z mem).mono part).mono_right right, ((cell z mem).mono links).mono_right right,
      ?_, ((h.member_apart tail mem (Ne.symm ne)).mono tailPart).mono_right right⟩
    have := h.next_apart sentinel mem
    rwa [BitVec.add_assoc] at this
  have lasts (z : Word) (mem : z ∈ s.ring) : lastLink heap z = lastLink m z := by
    have left : Part (z + 40#64, 8) (z + 40#64, 16) := .head (by omega)
    have inside : z ∈ (v + 256#64) :: s.ring := .tail _ mem
    refine read_copied (changes_copy changes ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨((cell z inside).mono part).mono_right left,
      ((cell z inside).mono links).mono_right left, ?_, (h.next_apart inside tail).symm⟩
    have := h.member_apart sentinel inside fun eq => (List.nodup_cons.mp h.ring_once).1 (eq ▸ mem)
    rw [BitVec.add_assoc] at this
    exact (this.mono (.head (by omega))).mono_right left
  refine h.renewed (F := []) order since.plain (by simp) ?_ rfl rfl now
    (h.flag_coin order since.plain ?_) (h.blocks_off (e := x) order) ?_ ?_ fun q => ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨.inr (.inr (.inr (.inl (by region)))), .inr (.inr (.inr (.inr (.inr
      ⟨x, at_, .refl⟩)))), .inr (.inr (.inr (.inr (.inl (by region))))), ?_⟩
    rcases h.member_part tail with eq | ⟨d, inside, -, eq⟩ <;> rw [eq] at tailPart
    · exact .inr (.inr (.inr (.inr (.inl tailPart))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨d, inside, tailPart⟩))))
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨.inl .refl, .inr ⟨x.node + 8#64, by simp, ?_⟩, .inr ⟨v + 256#64, .head _, ?_⟩,
      .inr ⟨_, ?_, tailPart⟩⟩
    · rw [BitVec.add_assoc]
      exact .refl
    · rw [BitVec.add_assoc]
      exact .head (by omega)
    · rw [← List.cons_append]
      exact List.mem_append_left _ tail
  · refine h.ring.added h.ring_once nexts lasts here ?_ ?_ ?_
    · rw [lastLink, BitVec.add_assoc]
      exact back
    · rw [nextLink, BitVec.add_assoc]
      exact next
    · rw [lastLink, BitVec.add_assoc]
      exact low
  · exact List.nodup_append.mpr ⟨h.once, List.nodup_singleton _, fun a one b two eq => new
      (List.mem_singleton.mp two ▸ eq ▸ one)⟩
  · rw [List.mem_append, List.mem_singleton, h.ringed, order]
    simp only [exists_middle, plain, flag]
    simp

end BtcLean.Impl.ISA.RV64.Chain
