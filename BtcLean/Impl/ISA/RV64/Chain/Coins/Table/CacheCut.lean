import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheErase
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable

/-!
# The view below a coin cache that loses an entry

The function `erase` of the table changes links and returns the node to the pool. It has no effect
on the view below.

Checked claims:

* `CacheBelow.erased`: the view below after the call, and the step for the cache as a whole.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {under : UtxoSet} {s : CacheShape} {x : Entry} {xs ys : List Entry} {G : List (Word × Nat)}
  {q : Word × Nat} {m heap : Memory}

/-- The entry `x` without a coin leaves the cache. The range `q` is the stack. -/
theorem CacheBelow.erased (h : CacheBelow p H B v w under (s.ranges v) G m)
    (old : CacheAt p H v s m) (order : s.entries = xs ++ x :: ys) (blank : x.coin = none)
    (new : CacheAt p H v (s.erased x (xs ++ ys)) heap)
    (since : Since H [] (q :: cutWork v s) 0 m heap) (same : Frozen p m heap)
    (off : ∀ f ∈ s.ranges v ++ G, Apart q f) :
    CacheBelow p H B v w under ((s.erased x (xs ++ ys)).ranges v) G heap ∧
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [q] 0 m
        ((s.erased x (xs ++ ys)).ranges v ++ G) heap := by
  have ranges := CacheShape.erased_ranges (v := v) order blank
  have away : TableRange v s q := .inr (.inr (.inr (.inr fun f mem => off f (by
    simp only [CacheShape.ranges, List.mem_cons, List.mem_append] at mem ⊢
    tauto))))
  have low : Copy m heap (v + BitVec.ofNat 64 0) (v + BitVec.ofNat 64 0) 16 :=
    old.edit_word (F := []) (x := x) since.plain (by simp)
      (List.forall_mem_cons.mpr ⟨.inl away, old.cut_range⟩) (order ▸ by simp) (.inl (by omega))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  refine h.table (c := 0) (d := 0) old new ⟨since.plain.view (F := []) (by simp)
    (List.forall_mem_cons.mpr ⟨⟨_, List.mem_append_right _ (.head _), .refl⟩, fun c mem => ?_⟩),
    by rw [ranges]; exact .refl, same⟩ low (List.forall_mem_singleton.mpr fun g mem =>
      off g (List.mem_append_right _ mem)) (Nat.le_refl _) ?_
  · obtain ⟨f, inside, part⟩ := old.cut_inside c mem
    exact ⟨f, List.mem_append_left _ inside, part⟩
  · rw [order]
    simp [CacheShape.erased]

end BtcLean.Impl.ISA.RV64.Chain
