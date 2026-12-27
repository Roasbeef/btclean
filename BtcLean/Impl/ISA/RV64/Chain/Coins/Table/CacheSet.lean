import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheEdited
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheLent

/-!
# Changes inside the node of an entry

The functions of the cache change the flags of an entry, its place in the ring, and its coin
object. The view below does not see such a change.

Checked claims:

* `CacheAt.place_inside`: the bytes of the nodes and of the ring are in the ranges of the cache.
* `CacheBelow.touched`: the view below after a change inside a node or inside the ring.
* `CacheAt.settled`: the cache after a function has written a spent coin to a lent object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {under : UtxoSet} {s : CacheShape} {x y : Entry} {xs ys : List Entry} {ring : List Word}
  {G T : List (Word × Nat)} {q : Word × Nat} {m heap : Memory}

/-- The bytes of a node, or the pointers of a member of the ring. -/
abbrev TouchRange (v : Word) (s : CacheShape) (x : Entry) (q : Word × Nat) : Prop :=
  Part q x.range ∨ ∃ z ∈ (v + 256#64) :: s.ring, Part q (z + 40#64, 16)

/-- These bytes are in the ranges of the cache, but not in the first words of its object. The
program may write them. -/
theorem CacheAt.place_inside (h : CacheAt p H v s m) (at_ : x ∈ s.entries)
    (touch : TouchRange v s x q) : (∃ f ∈ s.ranges v, Part q f) ∧ Apart q (v, 16) ∧
      H.Owned m q.1 q.2 ∧ ∀ y, Hits q y → p.writable y := by
  have reach {r : Word × Nat} (part : Part q r) (own : Span p.writable r.1 r.2) (y : Word)
      (hit : Hits q y) : p.writable y := by
    obtain ⟨i, lt, eq⟩ := (part y hit).offset
    exact eq ▸ own.2 i lt
  have node (d : Entry) (mem : d ∈ s.entries) (part : Part q d.range) :
      (∃ f ∈ s.ranges v, Part q f) ∧ Apart q (v, 16) ∧ H.Owned m q.1 q.2 ∧
        ∀ y, Hits q y → p.writable y := by
    obtain ⟨f, inside, whole⟩ := h.cell_inside (CacheShape.range_mem mem)
    exact ⟨⟨f, inside, part.trans whole⟩,
      ((h.node_object mem).symm.mono part).mono_right (.head (by omega)),
      taken_part (h.entries d mem).taken part, reach part (h.entries d mem).own.write⟩
  rcases touch with part | ⟨z, mem, part⟩
  · exact node x at_ part
  · rcases h.member_part mem with eq | ⟨d, inside, -, eq⟩ <;> rw [eq] at part
    · have whole : Part q (v, 456) := part.trans (part_slice (o := 296) (by omega))
      exact ⟨⟨_, .head _, whole⟩, Apart.mono (by region) part, taken_part h.taken whole,
        reach whole h.object.write⟩
    · exact node d inside (part.trans (part_slice (o := 48) (by omega)))

/-- The view below after a change inside the entry `x` or inside the ring. -/
theorem CacheBelow.touched (h : CacheBelow p H slots B v w under (s.ranges v) G m)
    (old : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (new : CacheAt p H v (s.renewed (xs ++ y :: ys) ring) heap) (blocks : y.blocks = x.blocks)
    (changes : Changes T m heap) (touch : ∀ q ∈ T, TouchRange v s x q) :
    CacheBelow p H slots B v w under ((s.renewed (xs ++ y :: ys) ring).ranges v) G heap ∧
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [] 0 m
        ((s.renewed (xs ++ y :: ys) ring).ranges v ++ G) heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have place := fun q mem => old.place_inside at_ (touch q mem)
  have same : Frozen p m heap := fun y fixed => changes y (outside_iff.mpr fun q mem hit =>
    fixed ((place q mem).2.2.2 y hit))
  have since := Since.changes (H := H) changes fun q mem => (place q mem).2.2.1
  refine h.edited old new (by simp [order]) since same
    (fun q mem => .inl (place q mem).1) (by simp)
    (fun q mem => (place q mem).2.1) ?_
  rw [CacheShape.renewed_ranges order blocks]
  exact .refl

/-- The entry `x` is not in the hands of another function any more, and it has no coin. -/
theorem CacheAt.settled (h : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys)
    (none : x.coin = none) (changes : Changes [(x.node + 72#64, 8), (x.node + 112#64, 4)] m heap)
    (value : readLE heap (x.node + 72#64) 8 = spentValue)
    (size : readLE heap (x.node + 108#64) 4 = 0#64) :
    CacheAt p H v (s.renewed (xs ++ { x with lent := false } :: ys) s.ring) heap := by
  have at_ : x ∈ s.entries := order ▸ by simp
  have entry := h.entries x at_
  have since := Since.changes (H := H) changes (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨taken_part entry.taken (part_slice (o := 72) (by omega)),
      taken_part entry.taken (part_slice (o := 112) (by omega))⟩)
  refine h.swapped (F := []) order since.plain (by simp) ?_ rfl rfl rfl rfl ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨.inr (.inr (.inr (by region))), .inr (.inr (.inr (by region)))⟩
  · unfold EntryCoin
    simp only [none]
    exact .inr ⟨value, by rw [BitVec.add_assoc]; exact size⟩
  · simp [Entry.blocks, none]

end BtcLean.Impl.ISA.RV64.Chain
