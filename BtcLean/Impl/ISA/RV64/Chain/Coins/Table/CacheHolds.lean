import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheBelow
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSwap

/-!
# A coin cache on top of another view

`CCoinsViewCache` has a table of entries and the address of the view below it. The entries and
the view below give the set of coins that the cache stands for.

Checked claims:

* `CacheHolds.after`: the cache survives a step that leaves its ranges and those of the view below
  alone.
* `CacheHolds.room_after`: such a step uses up what it requests.
* `CacheHolds.quiet`: a step that writes only to the stack changes nothing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The cache at `v` with the shape `s` stands for `coins`. The view below is at `w`, stands for
`under` and has the ranges `G`. -/
structure CacheHolds (p : Permissions) (H : Heap (Data p))
    (slots : Word × Word) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (m : Memory) : Prop extends CacheBelow p H slots B v w under (s.ranges v) G m where
  /-- The table of the entries. -/
  cache : CacheAt p H v s m
  /-- The coins. -/
  means : CacheCoins s coins under

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {S T G : List (Word × Nat)} {k : Nat}
  {m heap : Memory}

/-- The cache survives a step that leaves its ranges alone. -/
theorem CacheHolds.after (h : CacheHolds p H slots B v coins s w under G m)
    (step : Through H H.room S T k m heap) (same : Frozen p m heap)
    (off : ∀ q ∈ S ++ T, ∀ f ∈ s.ranges v ++ G, Apart q f) :
    CacheHolds p H slots B v coins s w under G heap := by
  have one : ∀ q ∈ S ++ T, ∀ f ∈ s.ranges v, Apart q f := fun q mem f inside =>
    off q mem f (List.mem_append_left _ inside)
  have copy : Copy m heap v v 456 := step.copy h.cache.taken fun q mem => one q mem _ (.head _)
  refine ⟨⟨?_, B.after h.base step same
    fun q mem g inside => off q mem g (List.mem_append_right _ inside), h.apart, ?_⟩,
    h.cache.through step one, h.means⟩
  · exact (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans h.below
  · rw [read_copied (copy_head copy (k := 8) (by omega))]
    exact h.virtual.frozen same

/-- Such a step uses up what it requests. -/
theorem CacheHolds.room_after (h : CacheHolds p H slots B v coins s w under G m)
    (step : Through H H.room S T k m heap) (same : Frozen p m heap)
    (off : ∀ q ∈ S ++ T, ∀ f ∈ s.ranges v ++ G, Apart q f) :
    ∀ n, cacheRoom B v m (n + k) → cacheRoom B v heap n := by
  have copy : Copy m heap v v 456 := step.copy h.cache.taken fun q mem =>
    off q mem _ (.head _)
  refine cacheRoom_step (c := k) h.below ((h.after step same off).below)
    (B.room_after h.base step same fun q mem g inside =>
      off q mem g (List.mem_append_right _ inside)) ?_ ?_
  · rw [read_copied (copy_slice copy (o := 400) (k := 8) (by omega))]
  · rw [read_copied (copy_slice copy (o := 416) (k := 8) (by omega))]
    omega

/-- A step that writes only to the stack. -/
theorem CacheHolds.quiet {q : Word × Nat} (h : CacheHolds p H slots B v coins s w under G m)
    (changes : Changes [q] m heap) (own : H.Owned m q.1 q.2) (write : Span p.writable q.1 q.2)
    (off : ∀ f ∈ s.ranges v ++ G, Apart q f) : CacheHolds p H slots B v coins s w under G heap ∧
      ViewStep p H (cacheRoom B v) (s.ranges v ++ G) [q] 0 m (s.ranges v ++ G) heap := by
  have step := Since.changes (H := H) changes (List.forall_mem_singleton.mpr own)
  have same : Frozen p m heap := changes_frozen changes (List.forall_mem_singleton.mpr write)
  have clear : ∀ c ∈ [] ++ [q], ∀ f ∈ s.ranges v ++ G, Apart c f := by
    simpa only [List.nil_append, List.forall_mem_singleton] using off
  exact ⟨h.after (S := []) step.plain same clear,
    .beside step same (h.room_after (S := []) step.plain same clear)⟩

end BtcLean.Impl.ISA.RV64.Chain
