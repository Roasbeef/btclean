import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheEdit
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLink
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake

/-!
# A coin cache without one of its entries

The function that removes an entry changes the pointers of the hash table and of the ring, the
number of entries and the head of one list of the pool. The node goes back to the pool.

Checked claims:

* `CacheAt.cut_range`, `CacheAt.cut_taken`, `CacheAt.cut_inside`, `CacheAt.cut_words`,
  `CacheAt.cut_pool`: the places of these words.
* `CacheAt.erased`: the cache is complete without the entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {x : Entry}
  {xs ys : List Entry} {q : Word × Nat} {m heap : Memory}

/-- What the function may change apart from the stack. -/
def cutWork (v : Word) (s : CacheShape) : List (Word × Nat) :=
  (v + 296#64, 16) :: (v + 408#64, 16) :: (s.array, 8 * s.count) :: headOf s.pool 15 ::
    (s.entries.map (fun d => (d.node, 8)) ++ s.entries.map fun d => (d.node + 48#64, 16))

/-- The parts of a cache without the entry `x`. -/
def CacheShape.erased (s : CacheShape) (x : Entry) (es : List Entry) : CacheShape :=
  { s with entries := es, ring := s.ring.erase (x.node + 8#64), free := x.range :: s.free }

/-- The head of a list is a part of the pool. -/
theorem head_part {P : Word} {i : Nat} (lt : i < 19) : Part (headOf P i) (P, 200) :=
  part_slice (by omega)

/-- The changes belong to the table or to the ring. -/
theorem CacheAt.cut_range (h : CacheAt p H v s m) : ∀ q ∈ cutWork v s, EditRange v s x q := by
  simp only [cutWork, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  exact ⟨.inr (.inl .refl), .inl (.inl (by region)), .inl h.array_range,
    .inl (.inr (.inl ⟨_, .head _, head_part (by omega)⟩)),
    fun d mem => .inl (.inr (.inr (.inl ⟨d, mem, .refl⟩))),
    fun d mem => .inr (.inr (.inl ⟨d, mem, .refl⟩))⟩

/-- They are in use. -/
theorem CacheAt.cut_taken (h : CacheAt p H v s m) :
    ∀ q ∈ cutWork v s, H.Owned m q.1 q.2 := by
  simp only [cutWork, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  exact ⟨taken_part h.taken (part_slice (o := 296) (by omega)),
    taken_part h.taken (part_slice (o := 408) (by omega)), h.array_taken,
    taken_part h.pooled.taken (head_part (by omega)),
    fun d mem => taken_part (h.entries d mem).taken (.head (by omega)),
    fun d mem => taken_part (h.entries d mem).taken (part_slice (o := 48) (by omega))⟩

/-- They are parts of the cache. -/
theorem CacheAt.cut_inside (h : CacheAt p H v s m) :
    ∀ q ∈ cutWork v s, ∃ f ∈ s.ranges v, Part q f := by
  have cell (d : Entry) (mem : d ∈ s.entries) (q : Word × Nat) (part : Part q d.range) :
      ∃ f ∈ s.ranges v, Part q f := by
    obtain ⟨f, inside, whole⟩ := h.cell_inside (CacheShape.range_mem mem)
    exact ⟨f, inside, part.trans whole⟩
  simp only [cutWork, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  exact ⟨⟨_, .head _, part_slice (o := 296) (by omega)⟩,
    ⟨_, .head _, part_slice (o := 408) (by omega)⟩, h.array_inside,
    ⟨_, .tail _ (.head _), head_part (by omega)⟩,
    fun d mem => cell d mem _ (.head (by omega)),
    fun d mem => cell d mem _ (part_slice (o := 48) (by omega))⟩

/-- The words of the object from 392 to 408 and the limit of the load do not change. -/
theorem CacheAt.cut_words (h : CacheAt p H v s m)
    (part : Part q (v + 392#64, 16) ∨ Part q (v + 424#64, 16)) :
    ∀ w ∈ cutWork v s, Apart w q := by
  have whole : Part q (v, 456) := part.elim
    (fun part => part.trans (part_slice (o := 392) (by omega)))
    fun part => part.trans (part_slice (o := 424) (by omega))
  have low : Part q (v, 440) := part.elim
    (fun part => part.trans (part_slice (o := 392) (by omega)))
    fun part => part.trans (part_slice (o := 424) (by omega))
  have node (d : Entry) (mem : d ∈ s.entries) : Apart d.range q :=
    (h.pooled.off (CacheShape.range_mem mem) h.pool_off).symm.mono_right whole
  simp only [cutWork, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  refine ⟨?_, ?_, h.words_off.symm.mono_right low, ?_, fun d mem => (node d mem).mono
    (.head (by omega)), fun d mem => (node d mem).mono (part_slice (o := 48) (by omega))⟩
  · rcases part with part | part
    · exact Apart.mono_right (by region) part
    · exact Apart.mono_right (by region) part
  · rcases part with part | part
    · exact Apart.mono_right (by region) part
    · exact Apart.mono_right (by region) part
  · exact ((h.pool_off _ (.head _)).symm.mono (head_part (by omega))).mono_right whole

/-- The pool sees only changes of its cells and of one of its heads. -/
theorem CacheAt.cut_pool (h : CacheAt p H v s m) :
    ∀ q ∈ cutWork v s, (∃ c ∈ [headOf s.pool 15] ++ s.cells, Part q c) ∨
      ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := by
  simp only [cutWork, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
  refine ⟨.inr fun f mem => (h.pool_off f mem).mono (part_slice (o := 296) (by omega)),
    .inr fun f mem => (h.pool_off f mem).mono (part_slice (o := 408) (by omega)), ?_,
    .inl ⟨_, .head _, .refl⟩, fun d mem => .inl ⟨_, .tail _ (CacheShape.entry_cell mem),
      .head (by omega)⟩, fun d mem => .inl ⟨_, .tail _ (CacheShape.entry_cell mem),
        part_slice (o := 48) (by omega)⟩⟩
  rcases h.array_case with eq | mem | mem
  · rw [eq]
    exact .inr fun f mem => (h.pool_off f mem).mono (part_slice (o := 440) (by omega))
  · exact .inl ⟨_, .tail _ (CacheShape.lone_cell (List.mem_append_left _ mem)), .refl⟩
  · exact .inr fun f inside => h.large_off mem f (.tail _ (List.mem_append_left _ inside))

/-- An entry without a coin takes no range with it. -/
theorem CacheShape.erased_ranges (order : s.entries = xs ++ x :: ys) (blank : x.coin = none) :
    (s.erased x (xs ++ ys)).ranges v = s.ranges v := by
  have blocks : (xs ++ ys).flatMap Entry.blocks = s.entries.flatMap Entry.blocks := by
    simp only [order, List.flatMap_append, List.flatMap_cons, Entry.blocks, blank,
      List.nil_append]
  simp only [CacheShape.ranges, CacheShape.erased, blocks]
  rfl

/-- The cache after the function has removed the entry `x`. The range `q` is the stack. -/
theorem CacheAt.erased (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (blank : x.coin = none) (stack : H.Owned m q.1 q.2) (off : ∀ f ∈ s.ranges v, Apart q f)
    (changes : Changes (q :: cutWork v s) m heap)
    (row : ∃ slot, RowAt heap s.array (v + 408#64) s.count slot ((xs ++ ys).map Entry.node) ∧
      ∀ d ∈ xs ++ ys, slot d.node = s.bucketOf d.key)
    (ring : Links heap (v + 256#64) (s.ring.erase (x.node + 8#64)) (v + 256#64))
    (size : readLE heap (v + 416#64) 8 = BitVec.ofNat 64 (xs ++ ys).length)
    (link : readLE heap x.node 8 = readLE m (headOf s.pool 15).1 8)
    (head : readLE heap (headOf s.pool 15).1 8 = x.node) :
    CacheAt p H v (s.erased x (xs ++ ys)) heap := by
  have since := Since.changes (H := H) changes
    (List.forall_mem_cons.mpr ⟨stack, h.cut_taken⟩)
  have step : Through H H.room [] (q :: cutWork v s) 0 m heap := since.plain
  have pool (f : Word × Nat) (mem : f ∈ poolParts s.pool s.links s.chunks) : Apart q f :=
    off f (.tail _ (List.mem_append_left _ mem))
  have away : TableRange v s q := .inr (.inr (.inr (.inr fun f mem => off f (by
    simp only [CacheShape.ranges, List.mem_cons, List.mem_append] at mem ⊢
    tauto))))
  have range : ∀ w ∈ q :: cutWork v s, EditRange v s x w :=
    List.forall_mem_cons.mpr ⟨.inl away, h.cut_range⟩
  have at_ : x ∈ s.entries := order ▸ by simp
  have word (o k : Nat) (fit : o + k ≤ 296 ∨ 312 ≤ o ∧ o + k ≤ 392) :=
    read_copied (h.edit_word step (by simp) range at_ fit)
  have high (o k : Nat) (part : Part (v + BitVec.ofNat 64 o, k) (v + 392#64, 16) ∨
      Part (v + BitVec.ofNat 64 o, k) (v + 424#64, 16)) :
      readLE heap (v + BitVec.ofNat 64 o) k = readLE m (v + BitVec.ofNat 64 o) k := by
    have whole : Part (v + BitVec.ofNat 64 o, k) (v, 456) := part.elim
      (fun part => part.trans (part_slice (o := 392) (by omega)))
      fun part => part.trans (part_slice (o := 424) (by omega))
    exact read_copied (step.copy (taken_part h.taken whole) (List.forall_mem_cons.mpr
      ⟨(off _ (.head _)).mono_right whole, h.cut_words part⟩))
  have sub : ∀ d ∈ xs ++ ys, d ∈ s.entries := fun d mem => by
    rw [order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have once := h.nodes_once
  rw [CacheShape.nodes, order, List.map_append, List.map_cons, List.nodup_middle,
    List.nodup_cons, ← List.map_append] at once
  have differ : ∀ d ∈ xs ++ ys, x.node ≠ d.node := fun d mem eq =>
    once.1 (eq ▸ List.mem_map_of_mem mem)
  have length : (xs ++ ys).length ≤ s.entries.length := by
    rw [order]
    simp
  have ranges := CacheShape.erased_ranges (v := v) order blank
  have cells : s.cells.Perm (x.range :: (s.erased x (xs ++ ys)).cells) := by
    simp only [CacheShape.cells, CacheShape.erased, order, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append]
    refine (List.Perm.append_left _ List.perm_middle).trans ?_
    exact List.perm_middle
  have member (y : Word) : y ∈ s.ring.erase (x.node + 8#64) ↔
      ∃ d ∈ xs ++ ys, (d.dirty = true ∨ d.fresh = true) ∧ y = d.node + 8#64 := by
    rw [h.once.mem_erase_iff, h.ringed]
    constructor
    · rintro ⟨ne, d, mem, flag, rfl⟩
      refine ⟨d, ?_, flag, rfl⟩
      rw [order] at mem
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with mem | rfl | mem
      · exact .inl mem
      · exact absurd rfl ne
      · exact .inr mem
    · rintro ⟨d, mem, flag, rfl⟩
      exact ⟨fun eq => differ d mem ((BitVec.add_left_inj _).mp eq).symm, d, sub d mem, flag, rfl⟩
  exact
    { object := h.object
      taken := step.owned h.taken (by simp)
      k0 := (word 368 8 (by omega)).trans h.k0
      k1 := (word 376 8 (by omega)).trans h.k1
      pool := (word 384 8 (by omega)).trans h.pool
      array := (high 392 8 (.inl (.head (by omega)))).trans h.array
      count := (high 400 8 (.inl (by region))).trans h.count
      size := size
      factor := (high 424 4 (.inr (.head (by omega)))).trans h.factor
      some := h.some
      few := h.few
      less := length.trans h.less
      owned := h.owned
      held := h.held.imp id (Or.imp id fun ⟨many, live, nonzero⟩ =>
        ⟨many, step.blocks _ _ (by dsimp only [CacheShape.erased]; omega) nonzero live
          (outside_iff.mpr (by simp)), nonzero⟩)
      row := row
      entries := fun d mem => h.edit_entry step (by simp) range at_ (sub d mem) (differ d mem)
      distinct := by
        have all := h.distinct
        rw [order, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
          ← List.map_append] at all
        exact all.2
      ring := ring
      once := h.once.erase _
      ringed := member
      pooled := (h.pooled.perm cells.symm).push (i := 15) (by omega) (by omega) since
        (List.forall_mem_cons.mpr ⟨.inr pool, fun w mem => (h.cut_pool w mem).imp
          (fun ⟨c, at_, part⟩ => ⟨c, ((List.Perm.append_left _ cells).mem_iff).mp at_, part⟩)
          id⟩) link head
      apart := ranges ▸ h.apart }

end BtcLean.Impl.ISA.RV64.Chain
