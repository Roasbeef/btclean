import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheRenew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable

/-!
# The view below a coin cache with a changed entry

A function of the cache changes one entry in its place. It takes no memory.

Checked claims:

* `CacheBelow.edited`: the view below after the change, and the step for the cache as a whole.
* `CacheShape.renewed_ranges`: the ranges of the cache depend only on the blocks of the entries.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {under : UtxoSet} {s : CacheShape} {x y : Entry} {xs ys es : List Entry} {ring : List Word}
  {G S T : List (Word × Nat)} {m heap : Memory}

/-- An entry with the same blocks. -/
theorem CacheShape.renewed_ranges (order : s.entries = xs ++ x :: ys) (same : y.blocks = x.blocks) :
    (s.renewed (xs ++ y :: ys) ring).ranges v = s.ranges v := by
  simp only [CacheShape.ranges, CacheShape.renewed, order, List.flatMap_append, List.flatMap_cons,
    same]
  rfl

/-- The changes `T` are inside the cache or inside the ranges `S`, which are apart from the
cache and from the view below. -/
theorem CacheBelow.edited (h : CacheBelow p H slots B v w under (s.ranges v) G m)
    (old : CacheAt p H v s m) (new : CacheAt p H v (s.renewed es ring) heap)
    (length : es.length = s.entries.length) (since : Since H [] T 0 m heap)
    (same : Frozen p m heap)
    (inside : ∀ q ∈ T, (∃ f ∈ s.ranges v, Part q f) ∨ ∃ c ∈ S, Part q c)
    (off : ∀ c ∈ S, ∀ f ∈ s.ranges v ++ G, Apart c f) (low : ∀ q ∈ T, Apart q (v, 16))
    (spread : Spread H m (s.ranges v) ((s.renewed es ring).ranges v)) :
    CacheBelow p H slots B v w under ((s.renewed es ring).ranges v) G heap ∧
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) S 0 m ((s.renewed es ring).ranges v ++ G)
        heap := by
  have step : Through H H.room (s.ranges v) S 0 m heap :=
    since.plain.view (F := []) (by simp) fun q mem => by
      rcases inside q mem with ⟨f, at_, part⟩ | ⟨f, at_, part⟩
      · exact ⟨f, List.mem_append_left _ at_, part⟩
      · exact ⟨f, List.mem_append_right _ at_, part⟩
  exact h.table (c := 0) (d := 0) old new ⟨step, spread, same⟩
    (since.copy (taken_part old.taken (.head (by omega))) low)
    (fun c mem g at_ => off c mem g (List.mem_append_right _ at_)) (Nat.le_refl _)
    (Nat.le_of_eq length)

end BtcLean.Impl.ISA.RV64.Chain
