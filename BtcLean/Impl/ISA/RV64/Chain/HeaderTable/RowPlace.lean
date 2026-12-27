import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.LinkZone

/-!
# A new node in the list of a hash table

The code for a new node writes at most four words: the link of the node, a link that leads to it
and one or two words of the array. This module says what the table is after these writes, without
any register.

Checked claims:

* `RowAt.placed`: a node of an empty bucket becomes the first one of the list.
* `RowAt.joined`: a node of another bucket becomes the first one of this bucket.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The word of the bucket `i`. -/
abbrev bucketCell (b : Word) (i : Nat) : Word × Nat := (b + BitVec.ofNat 64 (8 * i), 8)

variable {p : Permissions} {l b x y a : Word} {n i : Nat} {ks : List Word} {slot : Word → Nat}
  {m heap : Memory} {S : List (Word × Nat)}

/-- A link that a step leaves alone. -/
theorem LinkZone.link_kept (zone : LinkZone p l b n ks) (changes : Changes S m heap)
    (mem : y ∈ l :: ks) (off : ∀ q ∈ S, (∃ z ∈ l :: ks, z ≠ y ∧ q = (z, 8)) ∨
      ∃ i < n, q = bucketCell b i) : readLE heap y 8 = readLE m y 8 := by
  refine read_copied (changes_copy changes fun q inside => ?_)
  rcases off q inside with ⟨z, at_, ne, rfl⟩ | ⟨i, lt, rfl⟩
  · exact zone.two at_ mem ne
  · exact (zone.away mem lt).symm

/-- A word of the array that a step leaves alone. -/
theorem LinkZone.word_kept (zone : LinkZone p l b n ks) (changes : Changes S m heap)
    (lt : i < n) (off : ∀ q ∈ S, (∃ z ∈ l :: ks, q = (z, 8)) ∨
      ∃ j < n, j ≠ i ∧ q = bucketCell b j) : bucketWord heap b i = bucketWord m b i := by
  refine read_copied (changes_copy changes fun q inside => ?_)
  rcases off q inside with ⟨z, at_, rfl⟩ | ⟨j, lt', ne, rfl⟩
  · exact zone.away at_ lt
  · exact zone.between ne lt' lt

/-- What the program writes for a node of an empty bucket. -/
def placeCells (l b x : Word) (slot : Word → Nat) (ks : List Word) : List (Word × Nat) :=
  (x, 8) :: (l, 8) :: bucketCell b (slot x) :: ks.head?.toList.map fun y => bucketCell b (slot y)

/-- The bucket of the node `x` is empty. The node becomes the first one of the list. -/
theorem RowAt.placed (zone : LinkZone p l b n (x :: ks)) (row : RowAt m b l n slot ks)
    (inside : ∀ y, slot y < n) (empty : bucketWord m b (slot x) = 0#64)
    (changes : Changes (placeCells l b x slot ks) m heap)
    (link : readLE heap x 8 = readLE m l 8) (first : readLE heap l 8 = x)
    (here : bucketWord heap b (slot x) = l)
    (head : ∀ y ∈ ks.head?, bucketWord heap b (slot y) = x) :
    RowAt heap b l n slot (x :: ks) := by
  obtain ⟨out, once⟩ := List.nodup_cons.mp zone.once
  have rest : (l :: ks).Nodup :=
    List.nodup_cons.mpr ⟨fun mem => out (.tail _ mem), (List.nodup_cons.mp once).2⟩
  refine row.front (fun y _ => inside y) rest (fun y mem => zone.live y ?_) empty link first
    (fun y mem => zone.link_kept changes (.tail _ (.tail _ mem)) ?_) here head
    fun i lt ne two => zone.word_kept changes lt ?_
  · simp only [List.mem_cons] at mem ⊢
    tauto
  · simp only [placeCells, List.forall_mem_cons, List.mem_map, Option.mem_toList]
    refine ⟨.inl ⟨x, by simp, fun eq => (List.nodup_cons.mp once).1 (eq ▸ mem), rfl⟩,
      .inl ⟨l, by simp, fun eq => out (.tail _ (eq ▸ mem)), rfl⟩, .inr ⟨_, inside x, rfl⟩, ?_⟩
    rintro q ⟨z, -, rfl⟩
    exact .inr ⟨_, inside z, rfl⟩
  · simp only [placeCells, List.forall_mem_cons, List.mem_map, Option.mem_toList]
    refine ⟨.inl ⟨x, by simp, rfl⟩, .inl ⟨l, by simp, rfl⟩, .inr ⟨_, inside x, ne.symm, rfl⟩, ?_⟩
    rintro q ⟨z, mem, rfl⟩
    exact .inr ⟨_, inside z, (two z mem).symm, rfl⟩

/-- The bucket of the node `x` leads to the word at `a`. The node becomes the first one of its
bucket. The bucket of the first node of the list stays the same. -/
theorem RowAt.joined (zone : LinkZone p l b n (x :: ks)) (row : RowAt m b l n slot ks)
    (inside : ∀ y, slot y < n) (word : bucketWord m b (slot x) = a) (used : a ≠ 0#64)
    (changes : Changes [(x, 8), (a, 8)] m heap) (link : readLE heap x 8 = readLE m a 8)
    (first : readLE heap a 8 = x) :
    ∃ ks' : List Word, ks'.Perm (x :: ks) ∧ RowAt heap b l n slot ks' ∧
      ∀ z ∈ ks'.head?, ∃ y ∈ ks.head?, slot y = slot z := by
  obtain ⟨out, once⟩ := List.nodup_cons.mp zone.once
  obtain ⟨new, old⟩ := List.nodup_cons.mp once
  have rest : (l :: ks).Nodup := List.nodup_cons.mpr ⟨fun mem => out (.tail _ mem), old⟩
  have more (y : Word) (mem : y ∈ l :: ks) : y ∈ l :: x :: ks := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have at_ : a ∈ l :: ks := word ▸ row.word_mem (word.trans_ne used) (inside x)
  have words (i : Nat) (lt : i < n) : bucketWord heap b i = bucketWord m b i :=
    zone.word_kept changes lt (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inl ⟨x, by simp, rfl⟩, .inl ⟨a, more a at_, rfl⟩⟩)
  obtain ⟨ks', perm, row'⟩ := row.into (x := x) (heap := heap) (fun z _ => inside z) rest
    (word.trans_ne used) (inside x) (by rw [word]; exact link) (by rw [word]; exact first)
    (fun z mem ne => zone.link_kept changes (more z mem) (by
      rw [word] at ne
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨.inl ⟨x, by simp, fun eq => ?_, rfl⟩, .inl ⟨a, more a at_, ne.symm, rfl⟩⟩
      rcases List.mem_cons.mp mem with same | mem
      · exact out (by simp [← same, eq])
      · exact new (eq ▸ mem)))
    words
  refine ⟨ks', perm, row', fun z top => ?_⟩
  exact row.led rest (zone.live l (.head _)) (inside z)
    ((words _ (inside z)).symm.trans (row'.leader top))

end BtcLean.Impl.ISA.RV64.Chain
