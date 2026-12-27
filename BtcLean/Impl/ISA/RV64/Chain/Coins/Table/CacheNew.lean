import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateNode
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAllocated
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.InsertNode.Inserted

/-!
# A coin cache with a new entry

`emplace` makes a node with an empty entry and adds it to the table.

Checked claims:

* `CacheAt.node`: the cache after `_M_allocate_node`.
* `CacheBelow.inserted`: the cache after `_M_insert_unique_node`.
* `CacheNew.quiet`: the cache after changes of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A new entry at `x` for `o`. It has no coin and no flags. -/
abbrev Entry.blank (x : Word) (o : OutPoint) : Entry := ⟨x, o, none, 0#64, false, false, false⟩

/-- The cache at `v` had the shape `s`. Now it has the shape `z` with the new entry at `x`. The
step from the memory `m` to the memory `heap` has used the stack `S`. -/
structure CacheNew (p : Permissions) (H : Heap (Data p))
    (slots : Word × Word) (B : CoinBase p H) (v : Word)
    (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat)) (o : OutPoint)
    (S : Word × Nat) (m : Memory) (x : Word) (z : CacheShape) (heap : Memory) : Prop
    extends CacheBelow p H slots B v w under (z.ranges v) G heap where
  /-- The table. -/
  cache : CacheAt p H v z heap
  /-- The entries. -/
  order : z.entries.Perm (.blank x o :: s.entries)
  /-- The ring of the changed entries. -/
  ring : z.ring = s.ring
  /-- Every cell of the pool holds an entry. -/
  whole : z.extra = []
  /-- What has changed. -/
  step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [S] 7 m (z.ranges v ++ G) heap

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)}
  {B : CoinBase p H} {v w x : Word}
  {under : UtxoSet} {G : List (Word × Nat)} {s : CacheShape} {o : OutPoint}
  {m heap : Memory}

/-- The cache after `_M_allocate_node`, which has used the stack `S`. The facts about the new
node are those of `NewNode`. -/
theorem CacheAt.node {S : Word × Nat} (h : CacheAt p H v s m) (whole : s.extra = [])
    (off : ∀ f ∈ s.ranges v, Apart S f)
    (new : BlankNode p x o heap ∧
      (∃ free rest links chunks, PoolAt p H s.pool ((x, 120) :: s.cells) free rest links chunks
        heap ∧ Spread H m (poolParts s.pool s.links s.chunks) (poolParts s.pool links chunks)) ∧
      Since H [] (S :: poolIdle s.pool s.free s.rest s.links) 6 m heap)
    (same : Frozen p m heap) :
    ∃ free rest links chunks, CacheAt p H v (s.allocated x free rest links chunks) heap ∧
      CacheEntryAt p H (.blank x o) heap ∧
      ViewStep p H H.room (s.ranges v) [S] 6 m
        ((s.allocated x free rest links chunks).ranges v) heap ∧ Copy m heap v v 56 := by
  obtain ⟨blank, ⟨free, rest, links, chunks, pooled, spread⟩, step⟩ := new
  have cache := h.allocated whole off step pooled spread
  have cell := pooled.cell (c := (x, 120)) (by simp)
  obtain ⟨key, flags, spent, code⟩ := blank
  refine ⟨free, rest, links, chunks, cache, ⟨cell.1, cell.2, key, ?_, .inr spent⟩,
    ⟨?_, h.allocated_spread spread, same⟩, ?_⟩
  · have low : readLE heap (x + 64#64) 1 = 0#64 := by
      simp only [readLE] at flags ⊢
      bv_decide
    exact low
  · refine step.plain.view (F := []) (by simp) (List.forall_mem_cons.mpr
      ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩, fun q mem => ?_⟩)
    obtain ⟨f, inside, part⟩ := h.work_inside q (.tail _ (List.mem_append_left _ mem))
    exact ⟨f, List.mem_append_left _ inside, part⟩
  · exact step.copy (taken_part h.taken (.head (by omega))) fun q mem =>
      (h.idle_object off q mem).1

/-- The cache after `_M_insert_unique_node`. The step from the memory `m` to the memory `mid` has
made the node. -/
theorem CacheBelow.inserted {free links chunks : List (Word × Nat)} {rest S : Word × Nat}
    {z : CacheShape} {a : Word} {c : Nat} {mid : Memory}
    (h : CacheBelow p H slots B v w under (s.ranges v) G m) (old : CacheAt p H v s m)
    (step : ViewStep p H H.room (s.ranges v) [S] 6 m
      ((s.allocated x free rest links chunks).ranges v) mid)
    (low : Copy m mid v v 56) (off : ∀ g ∈ G, Apart S g) (part : Part (a - 4352#64, 4352) S)
    (new : InsertedAs p H v (s.allocated x free rest links chunks) (.blank x o) a mid z c heap)
    (same : Frozen p mid heap) : CacheNew p H slots B v s w under G o S m x z heap := by
  obtain ⟨cache, order, ⟨-, -, -, ring⟩, whole, next, cost, spread, words⟩ := new
  have all := step.trans ⟨next, spread, same⟩ (List.forall_mem_singleton.mpr
    (.inl ⟨S, by simp, part⟩))
  have cost : c + reserve z.count ≤ reserve s.count := cost
  have length : z.entries.length = s.entries.length + 1 := order.length_eq
  have first : Copy m heap v v 16 := fun i lt => (words i (by omega)).trans (low i (by omega))
  obtain ⟨below, step⟩ := h.table (d := 7) old cache all first
    (List.forall_mem_singleton.mpr off) (by omega) (by omega)
  exact ⟨below, cache, order, ring, whole, step⟩

/-- The cache after changes of the stack. -/
theorem CacheNew.quiet {S q : Word × Nat} {z : CacheShape} {out : Memory}
    (h : CacheNew p H slots B v s w under G o S m x z heap) (changes : Changes [q] heap out)
    (own : H.Owned heap q.1 q.2) (write : Span p.writable q.1 q.2)
    (off : ∀ f ∈ z.ranges v ++ G, Apart q f) (part : Part q S) :
    CacheNew p H slots B v s w under G o S m x z out := by
  have since := Since.changes (H := H) changes (List.forall_mem_singleton.mpr own)
  have same : Frozen p heap out := changes_frozen changes (List.forall_mem_singleton.mpr write)
  have offC : ∀ f ∈ z.ranges v, Apart q f := fun f mem => off f (List.mem_append_left _ mem)
  have cache := h.cache.through (F := []) since.plain (List.forall_mem_singleton.mpr offC)
  have low : Copy heap out v v 16 := changes_copy changes (List.forall_mem_singleton.mpr
    ((offC _ (.head _)).mono_right (.head (by omega))))
  obtain ⟨below, step⟩ := h.table (d := 0) h.cache cache (.beside since same since.room) low
    (List.forall_mem_singleton.mpr fun g mem => off g (List.mem_append_right _ mem))
    (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨below, cache, h.order, h.ring, h.whole, h.step.trans step
    (List.forall_mem_singleton.mpr (.inl ⟨S, by simp, part⟩))⟩

end BtcLean.Impl.ISA.RV64.Chain
