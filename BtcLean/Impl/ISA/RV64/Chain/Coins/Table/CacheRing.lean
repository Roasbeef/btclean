import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLink
import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.RowCut

/-!
# The pointers of the ring of the changed entries

The members of the ring are the sentinel in the object and the entries with a flag. Each member
has two pointers at 40 and 48. This module says where these pointers are.

Checked claims:

* `CacheAt.member_case`: a member is the sentinel or belongs to an entry.
* `CacheAt.member_own`, `CacheAt.member_part`: the place of the two pointers.
* `CacheAt.member_apart`: the pointers of two members do not overlap.
* `CacheAt.unlinked`: the ring without one of its members.
* `CacheAt.member_link`, `CacheAt.member_array`: they are apart from the hash table.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v y z : Word} {s : CacheShape} {e : Entry}
  {q : Word × Nat} {m heap out : Memory} {as bs : List Word}

/-- A member of the ring. -/
theorem CacheAt.member_case (h : CacheAt p H v s m) (mem : z ∈ (v + 256#64) :: s.ring) :
    z = v + 256#64 ∨ ∃ d ∈ s.entries, z = d.node + 8#64 := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .inl rfl
  · obtain ⟨d, at_, -, eq⟩ := (h.ringed z).mp mem
    exact .inr ⟨d, at_, eq⟩

/-- The pointers belong to the object or to a node. -/
theorem CacheAt.member_part (h : CacheAt p H v s m) (mem : z ∈ (v + 256#64) :: s.ring) :
    (z + 40#64, 16) = (v + 296#64, 16) ∨
      ∃ d ∈ s.entries, z = d.node + 8#64 ∧ (z + 40#64, 16) = (d.node + 48#64, 16) := by
  rcases h.member_case mem with rfl | ⟨d, at_, rfl⟩
  · exact .inl (by rw [BitVec.add_assoc]; rfl)
  · exact .inr ⟨d, at_, rfl, by rw [BitVec.add_assoc]; rfl⟩

/-- The program may use the pointers. -/
theorem CacheAt.member_own (h : CacheAt p H v s m) (mem : z ∈ (v + 256#64) :: s.ring) :
    Owned p.readable p.writable 8 (z + 40#64, 16) := by
  have object := h.object
  rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩
  · rw [eq]
    region
  · have own := (h.entries d at_).own
    rw [eq]
    region

/-- The pointers are apart from a range outside the cache. -/
theorem CacheAt.member_off (h : CacheAt p H v s m) (mem : z ∈ (v + 256#64) :: s.ring)
    (off : ∀ f ∈ s.ranges v, Apart q f) : Apart q (z + 40#64, 16) := by
  rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq]
  · exact (off _ (.head _)).mono_right (part_slice (o := 296) (by omega))
  · exact (h.node_off at_ off).mono_right (part_slice (o := 48) (by omega))

/-- The nodes are apart from the object. -/
theorem CacheAt.node_object (h : CacheAt p H v s m) (mem : e ∈ s.entries) :
    Apart (v, 456) e.range := h.pooled.off (CacheShape.range_mem mem) h.pool_off

/-- The pointers of two members do not overlap. -/
theorem CacheAt.member_apart (h : CacheAt p H v s m) (one : z ∈ (v + 256#64) :: s.ring)
    (two : y ∈ (v + 256#64) :: s.ring) (ne : z ≠ y) : Apart (z + 40#64, 16) (y + 40#64, 16) := by
  have inner (d : Entry) : Part (d.node + 48#64, 16) d.range := part_slice (o := 48) (by omega)
  have outer : Part (v + 296#64, 16) (v, 456) := part_slice (o := 296) (by omega)
  rcases h.member_case one with rfl | ⟨d, at1, rfl⟩ <;>
    rcases h.member_case two with rfl | ⟨e, at2, rfl⟩
  · exact absurd rfl ne
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ((h.node_object at2).mono outer).mono_right (inner e)
  · simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ((h.node_object at1).symm.mono (inner d)).mono_right outer
  · have other : d.node ≠ e.node := fun eq => ne (by rw [eq])
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ((h.entries_apart at1 at2 other).mono (inner d)).mono_right (inner e)

/-- The pointers are apart from the links of the hash table. -/
theorem CacheAt.member_link (h : CacheAt p H v s m) (one : z ∈ (v + 256#64) :: s.ring)
    (two : y ∈ (v + 408#64) :: s.nodes) : Apart (z + 40#64, 16) (y, 8) := by
  have inner (d : Entry) : Part (d.node + 48#64, 16) d.range := part_slice (o := 48) (by omega)
  have outer : Part (v + 296#64, 16) (v, 456) := part_slice (o := 296) (by omega)
  have low : Part (v + 408#64, 8) (v, 456) := part_slice (o := 408) (by omega)
  rcases h.member_part one with eq | ⟨d, at1, -, eq⟩ <;> rw [eq] <;>
    rcases List.mem_cons.mp two with rfl | mem
  · region
  · obtain ⟨e, at2, rfl⟩ := List.mem_map.mp mem
    exact ((h.node_object at2).mono outer).mono_right (.head (by omega))
  · exact ((h.node_object at1).symm.mono (inner d)).mono_right low
  · obtain ⟨e, at2, rfl⟩ := List.mem_map.mp mem
    by_cases same : d.node = e.node
    · rw [same]
      region
    · exact ((h.entries_apart at1 at2 same).mono (inner d)).mono_right (.head (by omega))

/-- They are apart from the array of the buckets. -/
theorem CacheAt.member_array (h : CacheAt p H v s m) (mem : z ∈ (v + 256#64) :: s.ring) :
    Apart (z + 40#64, 16) (s.array, 8 * s.count) := by
  rcases h.member_part mem with eq | ⟨d, at_, -, eq⟩ <;> rw [eq]
  · exact h.words_off.mono (part_slice (o := 296) (by omega))
  · exact (h.array_cell (List.mem_append_left _ (List.mem_map_of_mem at_))).symm.mono
      (part_slice (o := 48) (by omega))

/-- The sentinel is not one of the entries. -/
theorem CacheAt.ring_once (h : CacheAt p H v s m) : ((v + 256#64) :: s.ring).Nodup := by
  refine List.nodup_cons.mpr ⟨fun mem => ?_, h.once⟩
  obtain ⟨d, at_, -, eq⟩ := (h.ringed _).mp mem
  have gap := (h.node_object at_).mono_right (part_slice (a := d.node) (o := 8) (k := 8)
    (by omega))
  exact apart_ne (gap.mono (part_slice (o := 256) (k := 8) (by omega))) (by decide) (by decide) eq

/-- The pointer to the next member after a change of a pointer of the member `z`. -/
theorem CacheAt.next_apart (h : CacheAt p H v s m) (one : z ∈ (v + 256#64) :: s.ring)
    (two : y ∈ (v + 256#64) :: s.ring) : Apart (z + 40#64, 8) (y + 48#64, 8) := by
  by_cases eq : z = y
  · rw [eq]
    region
  · exact ((h.member_apart one two eq).mono (.head (by omega))).mono_right (by region)

/-- The two neighbours of the member `y` lead to each other. -/
theorem CacheAt.unlinked (h : CacheAt p H v s m)
    (ring : Links heap (v + 256#64) s.ring (v + 256#64)) (split : s.ring = as ++ y :: bs)
    (changes : Changes [(bs.headD (v + 256#64) + 40#64, 8), (as.getLastD (v + 256#64) + 48#64, 8)]
      heap out) (back : readLE out (bs.headD (v + 256#64) + 40#64) 8 = as.getLastD (v + 256#64))
    (here : readLE out (as.getLastD (v + 256#64) + 48#64) 8 = bs.headD (v + 256#64)) :
    Links out (v + 256#64) (s.ring.erase y) (v + 256#64) := by
  have all := h.ring_once
  have members : ∀ z, z ∈ (v + 256#64) :: (as ++ bs) → z ∈ (v + 256#64) :: s.ring := fun z mem => by
    rw [split]
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  have memL : as.getLastD (v + 256#64) ∈ (v + 256#64) :: s.ring := by
    have := last_near (v + 256#64) as
    refine members _ ?_
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have headN : bs.headD (v + 256#64) ∈ bs ++ [v + 256#64] := by cases bs <;> simp
  have memN : bs.headD (v + 256#64) ∈ (v + 256#64) :: s.ring := by
    refine members _ ?_
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at headN ⊢
    tauto
  have once : ((v + 256#64) :: (as ++ y :: bs)).Nodup := split ▸ all
  have out : y ∉ as := fun mem =>
    (List.nodup_append.mp (List.nodup_cons.mp once).2).2.2 y mem y (.head _) rfl
  have fewer : ((v + 256#64) :: as).Nodup :=
    once.sublist (List.Sublist.cons_cons _ (List.sublist_append_left _ _))
  have cross : ∀ z ∈ (v + 256#64) :: as, z ∉ bs := fun z one two => by
    rw [← List.cons_append] at once
    exact (List.nodup_append.mp once).2.2 z one z (.tail _ two) rfl
  have back2 : (bs ++ [v + 256#64]).Nodup := by
    refine List.nodup_append.mpr ⟨?_, by simp, fun z mem w at_ eq => ?_⟩
    · exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp once).2).2.1).2
    · rw [List.mem_singleton.mp at_] at eq
      exact cross _ (.head _) (eq ▸ mem)
  rw [split, List.erase_append_right _ out, List.erase_cons_head]
  refine (split ▸ ring).removed fewer (fun z mem ne => ?_) (fun z mem ne => ?_) (fun mem => ?_)
    back2 (cross _ (last_near _ _)) here back
  · refine read_copied (changes_copy changes ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨h.next_apart memN (members z mem), ?_⟩
    exact ((h.member_apart memL (members z mem) ne.symm).mono (by region)).mono_right (by region)
  · have mem' : z ∈ (v + 256#64) :: (as ++ bs) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto
    refine read_copied (changes_copy changes ?_)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((h.member_apart memN (members z mem') ne.symm).mono (.head (by omega))).mono_right
      (.head (by omega)), (h.next_apart (members z mem') memL).symm⟩
  · rcases List.mem_append.mp headN with at_ | at_
    · exact cross _ (.tail _ mem) at_
    · rw [List.mem_singleton.mp at_] at mem
      exact (List.nodup_cons.mp fewer).1 mem

/-- The table survives a change of the pointers of the ring. -/
theorem CacheAt.ring_row {ks : List Word} {slot : Word → Nat} {S : List (Word × Nat)}
    (h : CacheAt p H v s m) (row : RowAt heap s.array (v + 408#64) s.count slot ks)
    (inside : ∀ y ∈ ks, y ∈ s.nodes ∧ slot y < s.count) (changes : Changes S heap out)
    (parts : ∀ q ∈ S, ∃ z ∈ (v + 256#64) :: s.ring, Part q (z + 40#64, 16)) :
    RowAt out s.array (v + 408#64) s.count slot ks := by
  have link (y : Word) (mem : y ∈ (v + 408#64) :: s.nodes) : Copy heap out y y 8 :=
    changes_copy changes fun q at_ => by
      obtain ⟨z, member, part⟩ := parts q at_
      exact (h.member_link member mem).mono part
  refine row.copied (link _ (.head _)) (fun y mem => link y (.tail _ (inside y mem).1))
    (changes_copy changes fun q at_ => ?_) fun y mem => (inside y mem).2
  obtain ⟨z, member, part⟩ := parts q at_
  exact (h.member_array member).mono part

end BtcLean.Impl.ISA.RV64.Chain
