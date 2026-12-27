import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCount
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheNew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheReleased
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CoinsBeside

/-!
# The entry that gets the coin

Checked claims:

* `CacheHolds.returned`: the entry of an outpoint that the cache has, after the function has put
  its new node back.
* `CacheNew.entry`: the new entry of an outpoint that the cache did not have.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The cache at `v` had the shape `s`. Now it has the shape `z`, and `e` is the entry of the
outpoint `o`. The function has not changed the coin of this entry yet. -/
structure StoreEntry (p : Permissions) (H : Heap (Data p))
    (slots : Word × Word) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (o : OutPoint) (S : Word × Nat) (m : Memory) (z : CacheShape) (xs : List Entry) (e : Entry)
    (ys : List Entry) (heap : Memory) : Prop where
  /-- The place of the entry. -/
  order : z.entries = xs ++ e :: ys
  /-- The outpoint. -/
  key : e.key = o
  /-- Every cell of the pool holds an entry. -/
  whole : z.extra = []
  /-- The other entries. -/
  beside : CoinsBeside (xs ++ ys) coins under o
  /-- The table. -/
  cache : CacheAt p H v z heap
  /-- The view below. -/
  below : CacheBelow p H slots B v w under (z.ranges v) G heap
  /-- What has changed. -/
  step : ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [S] 7 m (z.ranges v ++ G) heap
  /-- No other function works on the entry. -/
  settled : e.lent = false
  /-- If the outpoint has no coin, the entry has none. The view below has none if the entry is not
  dirty. -/
  spent : coins.lookup o = none → e.coin = none ∧ (e.dirty = false → under.lookup o = none)
  /-- The view below has no coin for a fresh entry. -/
  fresh : e.fresh = true → under.lookup o = none

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)}
  {B : CoinBase p H} {v w x : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {S : Word × Nat} {xs ys : List Entry} {e : Entry} {m mid heap out : Memory}

/-- The cache has the entry `e` for the outpoint, and the new node at `x` is free again. -/
theorem CacheHolds.returned {free links chunks : List (Word × Nat)} {rest : Word × Nat}
    (h : CacheHolds p H slots B v coins s w under G m)
    (cache : CacheAt p H v (s.allocated x free rest links chunks) mid)
    (step : ViewStep p H H.room (s.ranges v) [S] 6 m
      ((s.allocated x free rest links chunks).ranges v) mid)
    (low : Copy m mid v v 56) (off : ∀ g ∈ G, Apart S g)
    (order : s.entries = xs ++ e :: ys) (key : e.key = o)
    (changes : Changes [(x, 8), headOf s.pool 15] mid heap)
    (link : readLE heap x 8 = readLE mid (headOf s.pool 15).1 8)
    (head : readLE heap (headOf s.pool 15).1 8 = x)
    (count : Changes [(v + 448#64, 8)] heap out) :
    StoreEntry p H slots B v coins s w under G o S m
      ((s.allocated x free rest links chunks).released x) xs e ys out := by
  generalize eq : s.allocated x free rest links chunks = t at *
  have pool : t.pool = s.pool := eq ▸ rfl
  have lone : t.extra = [(x, 120)] := eq ▸ rfl
  have entries : (t.released x).entries = xs ++ e :: ys := by rw [← order, ← eq]; rfl
  rw [← pool] at changes link head
  obtain ⟨cache', -⟩ := cache.released lone changes link head
  have countPart : Part (v + 448#64, 8) (v, 456) := part_slice (o := 448) (by omega)
  have cache'' := cache'.counted (S := (0#64, 0)) entries (count.mono (by simp))
    (fun i lt => absurd lt (Nat.not_lt_zero _)) fun f _ y hit => absurd hit (Nat.not_lt_zero _)
  have ranges : (t.released x).ranges v = t.ranges v := rfl
  have mine : (x, 120) ∈ t.small ++ t.extra := List.mem_append_right _ (lone ▸ .head _)
  have inside := CacheShape.cell_mem (CacheShape.lone_cell mine)
  have cell := cache.pooled.cell inside
  obtain ⟨f, cellIn, cellPart⟩ := cache.cell_inside inside
  have headPart : Part (headOf t.pool 15) (t.pool, 200) := head_part (by omega)
  have three {P : Word × Nat → Prop} (one : P (x, 8)) (two : P (headOf t.pool 15))
      (last : P (v + 448#64, 8)) :
      ∀ q ∈ [(x, 8), headOf t.pool 15, (v + 448#64, 8)], P q := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨one, two, last⟩
  have all : Changes [(x, 8), headOf t.pool 15, (v + 448#64, 8)] mid out :=
    (changes.mono (by simp)).trans (count.mono (by simp))
  have since := Since.changes (H := H) all (three (P := fun q => H.Owned mid q.1 q.2)
    (taken_part cell.2 (.head (by omega))) (taken_part cache.pooled.taken headPart)
    (taken_part cache.taken countPart))
  have still : Frozen p mid out := changes_frozen all (three
    (P := fun q => Span p.writable q.1 q.2) (by
      simpa using cell.1.write.field 0 8 (by omega))
    (cache.pooled.object.write.field _ 8 (by omega)) (cache.object.write.field 448 8 (by omega)))
  have after : ViewStep p H H.room (t.ranges v) [] 0 mid (t.ranges v) out := by
    refine ⟨since.plain.view (F := []) (by simp) (three ?_ ?_ ?_), .refl, still⟩
    · exact ⟨f, List.mem_append_left _ cellIn, .trans (.head (by omega)) cellPart⟩
    · exact ⟨_, List.mem_append_left _ (.head _), headPart.trans cache.pool_part⟩
    · exact ⟨_, List.mem_append_left _ (.head _), countPart⟩
  have words : Copy mid out v v 16 := by
    refine since.copy (taken_part cache.taken (.head (by omega))) (three ?_ ?_ (by region))
    · exact ((cache.cell_off inside).symm.mono (.head (by omega))).mono_right
        (.head (by omega))
    · exact ((cache.front_off _ (.head _)).symm.mono headPart).mono_right (.head (by omega))
  obtain ⟨below, whole⟩ := h.toCacheBelow.table (c := 6) (d := 7) h.cache cache''
    (step.trans after (by simp)) (copy_trans words fun i lt => low i (by omega))
    (List.forall_mem_singleton.mpr off) (by
      have : (t.released x).count = s.count := by rw [← eq]; rfl
      rw [this]
      omega) (by
      have : (t.released x).entries = s.entries := by rw [← eq]; rfl
      rw [this]
      omega)
  have at_ : e ∈ s.entries := order ▸ by simp
  exact ⟨entries, key, rfl, h.means.beside h.cache.distinct order key, cache'', below, whole,
    h.means.settled e at_, fun none => by
      have here := h.means.here e at_
      rw [key, none] at here
      exact ⟨here.symm, fun clean => by rw [← key, ← h.means.clean e at_ clean, ← here]⟩,
    fun flag => key ▸ h.means.fresh e at_ flag⟩

/-- The cache has a new entry for the outpoint. -/
theorem CacheNew.entry {z : CacheShape} (new : CacheNew p H slots B v s w under G o S m x z heap)
    (means : CacheCoins s coins under) (none : ∀ e ∈ s.entries, e.key ≠ o) :
    ∃ xs ys, StoreEntry p H slots B v coins s w under G o S m z xs (.blank x o) ys heap := by
  obtain ⟨below, cache, order, -, whole, step⟩ := new
  obtain ⟨xs, ys, eq⟩ := List.append_of_mem (order.mem_iff.mpr (.head _))
  have same : (xs ++ ys).Perm s.entries :=
    (List.perm_middle.symm.trans (eq ▸ order)).cons_inv
  exact ⟨xs, ys, eq, rfl, whole, means.beside_new same none, cache, below, step, rfl,
    fun gone => ⟨rfl, fun _ => (means.absent none).symm.trans gone⟩, fun flag => by
      simp at flag⟩

end BtcLean.Impl.ISA.RV64.Chain
