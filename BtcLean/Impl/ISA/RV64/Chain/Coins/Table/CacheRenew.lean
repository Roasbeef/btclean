import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheEdit
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLink

/-!
# A coin cache with another version of one entry

The functions of the cache change the coin and the flags of one entry `x`. They also count the
memory of the scripts, and a new flag puts the entry into the ring of the changed entries. The
result is a cache with an entry `y` in the place of `x`.

Checked claims:

* `RenewRange.edit`: the functions change only ranges that a change of an entry may write.
* `CacheAt.renewed`: the cache is complete with the entry `y`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {v : Word} {s : CacheShape} {d e x y : Entry}
  {xs ys : List Entry} {ring : List Word} {q c : Word × Nat} {F T : List (Word × Nat)}
  {R : Memory → Nat → Prop} {k o : Nat} {m heap : Memory}

/-- A range that a new version of the entry `x` may change: ranges outside the cache, the state of
the growth policy, the counter of the memory, the flags and the coin of the entry and the pointers
of the ring. -/
def RenewRange (v : Word) (s : CacheShape) (x : Entry) (q : Word × Nat) : Prop :=
  (∀ f ∈ s.ranges v, Apart q f) ∨ Part q (v + 432#64, 8) ∨ Part q (v + 448#64, 8) ∨
    Part q (x.node + 64#64, 56) ∨ Part q (v + 296#64, 16) ∨
      ∃ d ∈ s.entries, Part q (d.node + 48#64, 16)

/-- The same parts with other entries and another ring. -/
def CacheShape.renewed (s : CacheShape) (es : List Entry) (ring : List Word) : CacheShape :=
  { s with entries := es, ring := ring }

/-- The ranges of the cache with the blocks of the entry `x` in front. -/
theorem CacheShape.ranges_split :
    ((s.renewed (xs ++ x :: ys) ring).ranges v).Perm
      (x.blocks ++ (s.renewed (xs ++ ys) ring).ranges v) := by
  have small : ((xs ++ x :: ys).flatMap Entry.blocks).Perm
      (x.blocks ++ (xs ++ ys).flatMap Entry.blocks) := by
    simp only [List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  have move (A B : List (Word × Nat)) : (A ++ (x.blocks ++ B)).Perm (x.blocks ++ (A ++ B)) := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  simp only [CacheShape.ranges, CacheShape.renewed]
  refine (List.Perm.cons _ (List.Perm.append_left _ ((List.Perm.append_left _ small).trans
    (move _ _)))).trans ?_
  exact (List.Perm.cons _ (move _ _)).trans (move [(v, 456)] _)

/-- Such a range is a range of a change of the entry. -/
theorem RenewRange.edit (range : RenewRange v s x q) : EditRange v s x q := by
  rcases range with off | here | here | here | here | here
  · exact .outside off
  · exact .inl (.inl (here.trans (by region)))
  · exact .inl (.inl (here.trans (by region)))
  · exact .inr (.inr (.inr here))
  · exact .inr (.inl here)
  · exact .inr (.inr (.inl here))

/-- The words of the object from 392 to 432 do not change. -/
theorem CacheAt.renew_word (h : CacheAt p H v s m) (range : RenewRange v s x q)
    (at_ : x ∈ s.entries) (low : 392 ≤ o) (high : o + k ≤ 432) :
    Apart q (v + BitVec.ofNat 64 o, k) := by
  have whole : Part (v + BitVec.ofNat 64 o, k) (v, 456) := part_slice (by omega)
  have node (d : Entry) (mem : d ∈ s.entries) : Apart d.range (v + BitVec.ofNat 64 o, k) :=
    (h.pooled.off (CacheShape.range_mem mem) h.pool_off).symm.mono_right whole
  rcases range with off | here | here | here | here | ⟨d, mem, here⟩
  · exact (off _ (.head _)).mono_right whole
  · exact (slice_apart (a := v) (o := o) (k := k) (q := 432) (j := 8) (by omega)
      (by omega)).mono here
  · exact (slice_apart (a := v) (o := o) (k := k) (q := 448) (j := 8) (by omega)
      (by omega)).mono here
  · exact (node x at_).mono (here.trans (part_slice (o := 64) (by omega)))
  · exact (slice_apart (a := v) (o := 296) (k := 16) (q := o) (j := k) (by omega)
      (by omega)).symm.mono here
  · exact (node d mem).mono (here.trans (part_slice (o := 48) (by omega)))

/-- The array does not change. -/
theorem CacheAt.renew_array (h : CacheAt p H v s m) (range : RenewRange v s x q)
    (at_ : x ∈ s.entries) : Apart q (s.array, 8 * s.count) := by
  have node (d : Entry) (mem : d ∈ s.entries) : Apart d.range (s.array, 8 * s.count) :=
    (h.array_cell (List.mem_append_left _ (List.mem_map_of_mem mem))).symm
  have usage : Apart (v + 448#64, 8) (s.array, 8 * s.count) := by
    have part : Part (v + 448#64, 8) (v, 456) := part_slice (o := 448) (by omega)
    rcases h.array_case with eq | mem | mem
    · rw [eq]
      region
    · exact (h.pooled.off (CacheShape.cell_mem (CacheShape.lone_cell
        (List.mem_append_left _ mem))) h.pool_off).mono part
    · exact (h.object_off _ (List.mem_append_right _ (List.mem_append_left _ mem))).mono part
  rcases range with off | here | here | here | here | ⟨d, mem, here⟩
  · exact h.array_off off
  · exact h.policy_off.mono here
  · exact usage.mono here
  · exact (node x at_).mono (here.trans (part_slice (o := 64) (by omega)))
  · exact h.words_off.mono (here.trans (part_slice (o := 296) (by omega)))
  · exact (node d mem).mono (here.trans (part_slice (o := 48) (by omega)))

/-- The links of the hash table do not change. -/
theorem CacheAt.renew_link (h : CacheAt p H v s m) (range : RenewRange v s x q)
    (at_ : x ∈ s.entries) (mem : e ∈ s.entries) : Apart q (e.node, 8) := by
  have whole : Part (e.node, 8) e.range := .head (by omega)
  have object := (h.pooled.off (CacheShape.range_mem mem) h.pool_off).mono_right whole
  have node (d : Entry) (inside : d ∈ s.entries) {o k : Nat} (low : 8 ≤ o) (fit : o + k ≤ 120)
      (here : Part q (d.node + BitVec.ofNat 64 o, k)) : Apart q (e.node, 8) := by
    by_cases eq : d.node = e.node
    · rw [eq] at here
      have := (slice_apart (a := e.node) (o := 0) (k := 8) (q := o) (j := k) (by omega)
        (by omega)).mono here
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · exact ((h.entries_apart inside mem eq).mono (here.trans (part_slice fit))).mono_right whole
  rcases range with off | here | here | here | here | ⟨d, inside, here⟩
  · exact (h.node_off mem off).mono_right whole
  · exact object.mono (here.trans (part_slice (o := 432) (by omega)))
  · exact object.mono (here.trans (part_slice (o := 448) (by omega)))
  · exact node x at_ (o := 64) (by omega) (by omega) here
  · exact object.mono (here.trans (part_slice (o := 296) (by omega)))
  · exact node d inside (o := 48) (by omega) (by omega) here

/-- The outpoint of the entry does not change. -/
theorem CacheAt.renew_key (h : CacheAt p H v s m) (range : RenewRange v s x q)
    (at_ : x ∈ s.entries) : Apart q (x.node + 8#64, 40) := by
  have whole : Part (x.node + 8#64, 40) x.range := part_slice (o := 8) (by omega)
  have object := (h.pooled.off (CacheShape.range_mem at_) h.pool_off).mono_right whole
  rcases range with off | here | here | here | here | ⟨d, inside, here⟩
  · exact (h.node_off at_ off).mono_right whole
  · exact object.mono (here.trans (part_slice (o := 432) (by omega)))
  · exact object.mono (here.trans (part_slice (o := 448) (by omega)))
  · exact Apart.mono (by region) here
  · exact object.mono (here.trans (part_slice (o := 296) (by omega)))
  · by_cases eq : d.node = x.node
    · rw [eq] at here
      exact Apart.mono (by region) here
    · exact ((h.entries_apart inside at_ eq).mono
        (here.trans (part_slice (o := 48) (by omega)))).mono_right whole

/-- The pool sees only changes of its cells in use. -/
theorem CacheAt.renew_pool (h : CacheAt p H v s m) (range : RenewRange v s x q)
    (at_ : x ∈ s.entries) :
    (∃ c ∈ s.cells, Part q c) ∨ ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := by
  have object {o k : Nat} (fit : o + k ≤ 456) (here : Part q (v + BitVec.ofNat 64 o, k)) :
      ∀ f ∈ poolParts s.pool s.links s.chunks, Apart q f := fun f mem =>
    (h.pool_off f mem).mono (here.trans (part_slice fit))
  rcases range with off | here | here | here | here | ⟨d, mem, here⟩
  · exact .inr fun f mem => off f (.tail _ (List.mem_append_left _ mem))
  · exact .inr (object (o := 432) (by omega) here)
  · exact .inr (object (o := 448) (by omega) here)
  · exact .inl ⟨_, CacheShape.entry_cell at_, here.trans (part_slice (o := 64) (by omega))⟩
  · exact .inr (object (o := 296) (by omega) here)
  · exact .inl ⟨_, CacheShape.entry_cell mem, here.trans (part_slice (o := 48) (by omega))⟩

/-- An entry has at most one block. -/
theorem Entry.blocks_apart : e.blocks.Pairwise Apart := by
  unfold Entry.blocks
  split
  · exact .nil
  · unfold coinBlock scriptBlock
    split
    · exact .nil
    · exact List.pairwise_singleton _ _

/-- The cache with the entry `y` in the place of the entry `x`. The two entries have the same node
and the same outpoint. The step leaves the ranges `F` of other views alone, so these are apart from
the cache. -/
theorem CacheAt.renewed (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (step : Through H R F T k m heap) (left : ∀ q ∈ F, ∀ f ∈ s.ranges v, Apart q f)
    (range : ∀ q ∈ T, RenewRange v s x q) (node : y.node = x.node) (key : y.key = x.key)
    (flags : readLE heap (x.node + 64#64) 1 = y.flags) (coin : EntryCoin p H y heap)
    (away : ∀ b ∈ y.blocks, ∀ f ∈ (s.renewed (xs ++ ys) ring).ranges v, Apart f b)
    (links : Links heap (v + 256#64) ring (v + 256#64)) (once : ring.Nodup)
    (ringed : ∀ q, q ∈ ring ↔ ∃ e ∈ xs ++ y :: ys, (e.dirty = true ∨ e.fresh = true) ∧
      q = e.node + 8#64) : CacheAt p H v (s.renewed (xs ++ y :: ys) ring) heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have edit : ∀ q ∈ T, EditRange v s x q := fun q mem => (range q mem).edit
  have both : ∀ q ∈ F ++ T, RenewRange v s x q :=
    List.forall_mem_append.mpr ⟨fun q mem => .inl (left q mem), range⟩
  have word (o k : Nat) (fit : o + k ≤ 296 ∨ 312 ≤ o ∧ o + k ≤ 392) :=
    read_copied (h.edit_word step left edit at_ fit)
  have high (o k : Nat) (low : 392 ≤ o) (fit : o + k ≤ 432) :
      Copy m heap (v + BitVec.ofNat 64 o) (v + BitVec.ofNat 64 o) k :=
    step.copy (taken_part h.taken (part_slice (by omega))) fun q mem =>
      h.renew_word (both q mem) at_ low fit
  have sub : ∀ d ∈ xs ++ ys, d ∈ s.entries := fun d mem => by
    rw [order]
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have nodes : (s.renewed (xs ++ y :: ys) ring).nodes = s.nodes := by
    simp only [CacheShape.nodes, CacheShape.renewed, order, List.map_append, List.map_cons, node]
  have split : ∀ d ∈ xs ++ y :: ys, d = y ∨ d ∈ xs ++ ys := fun d mem => by
    simp only [List.mem_append, List.mem_cons] at mem ⊢
    tauto
  have many := h.nodes_once
  rw [CacheShape.nodes, order, List.map_append, List.map_cons, List.nodup_middle,
    List.nodup_cons, ← List.map_append] at many
  have differ : ∀ d ∈ xs ++ ys, x.node ≠ d.node := fun d mem eq =>
    many.1 (eq ▸ List.mem_map_of_mem mem)
  have cells : (s.renewed (xs ++ y :: ys) ring).cells = s.cells := by
    simp only [CacheShape.cells, CacheShape.renewed, order, List.map_append, List.map_cons,
      Entry.range, node]
    rfl
  have old := h.entries x at_
  have length : (xs ++ y :: ys).length = s.entries.length := by simp [order]
  exact
    { object := h.object
      taken := step.owned h.taken fun f mem => left f mem _ (.head _)
      k0 := (word 368 8 (by omega)).trans h.k0
      k1 := (word 376 8 (by omega)).trans h.k1
      pool := (word 384 8 (by omega)).trans h.pool
      array := (read_copied (high 392 8 (by omega) (by omega))).trans h.array
      count := (read_copied (high 400 8 (by omega) (by omega))).trans h.count
      size := (read_copied (high 416 8 (by omega) (by omega))).trans (length ▸ h.size)
      factor := (read_copied (high 424 4 (by omega) (by omega))).trans h.factor
      some := h.some
      few := h.few
      less := length ▸ h.less
      owned := h.owned
      held := h.held.imp id (Or.imp id fun ⟨more, live, nonzero⟩ =>
        ⟨more, step.blocks _ _ (by dsimp only [CacheShape.renewed]; omega) nonzero live
          (outside_apart (a := s.array) (n := 8 * s.count) (fun q mem => h.array_off (left q mem))
            (by
              change (s.array - s.array).toNat < 8 * s.count
              rw [BitVec.sub_self]
              exact Nat.mul_pos (by decide) h.some)), nonzero⟩)
      row := by
        obtain ⟨slot, row, place⟩ := h.row
        have inside (z : Word) (mem : z ∈ s.nodes) : slot z < s.count := by
          obtain ⟨d, here, rfl⟩ := List.mem_map.mp mem
          exact place d here ▸ CacheShape.bucket_lt h.some _
        refine ⟨slot, ?_, fun d mem => ?_⟩
        · rw [nodes]
          refine row.copied (high 408 8 (by omega) (by omega)) (fun z mem => ?_)
            (step.copy h.array_taken fun q mem => h.renew_array (both q mem) at_) inside
          obtain ⟨d, here, rfl⟩ := List.mem_map.mp mem
          exact step.copy (taken_part (h.entries d here).taken (.head (by omega))) fun q inside =>
            h.renew_link (both q inside) at_ here
        · rcases split d mem with rfl | mem
          · rw [node, key]
            exact place x at_
          · exact place d (sub d mem)
      entries := fun d mem => by
        rcases split d mem with rfl | mem
        · have part : Part (x.node + 8#64, 40) (x.node, 120) := part_slice (o := 8) (by omega)
          have copy : Copy m heap (x.node + 8#64) (x.node + 8#64) 40 :=
            step.copy (taken_part old.taken part) fun q mem => h.renew_key (both q mem) at_
          exact ⟨node ▸ old.own, node ▸ step.owned old.taken fun f mem =>
            h.node_off at_ (left f mem), by
              rw [node, key]
              exact old.key.copied (copy_head copy (by omega)), node ▸ flags, coin⟩
        · exact h.edit_entry step left edit at_ (sub d mem) (differ d mem)
      distinct := by
        have all := h.distinct
        rw [order] at all
        simpa only [CacheShape.renewed, List.map_append, List.map_cons, key] using all
      ring := links
      once := once
      ringed := ringed
      pooled := by
        rw [cells]
        exact h.pooled.through step
          (fun q mem f at_ => left q mem f (.tail _ (List.mem_append_left _ at_)))
          fun q mem => h.renew_pool (range q mem) at_
      apart := by
        have all := h.apart
        have same : s = s.renewed (xs ++ x :: ys) s.ring := by rw [← order]; rfl
        rw [same, CacheShape.ranges_split.pairwise_iff fun gap => gap.symm,
          List.pairwise_append] at all
        rw [CacheShape.ranges_split.pairwise_iff fun gap => gap.symm]
        exact List.pairwise_append.mpr ⟨Entry.blocks_apart, all.2.1, fun b one f two =>
          (away b one f two).symm⟩ }

end BtcLean.Impl.ISA.RV64.Chain
