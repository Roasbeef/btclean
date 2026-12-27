import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Setting

/-!
# The conditions of the lookup in a coin cache

Checked claims:

* `FindSite.after`, `FindSite.walks`: the cache and the outpoint survive changes of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- What `_M_find_before_node` needs. The cache is at `v`, and A2 is the address of the
outpoint `o`. -/
structure FindSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (v : Word)
    (s : CacheShape) (o : OutPoint) (cell : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The setting of the program. -/
  setting : CoinSetting p lib H cell m
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4176#64) 4176
  /-- The cache. -/
  cache : CacheAt p H v s m
  /-- The cache is not on the stack. -/
  off : ∀ f ∈ s.ranges v, Apart (r 2 - 4176#64, 4176) f
  /-- The outpoint. -/
  point : OutPointAt p (r 12) o m
  /-- The outpoint is not on the stack. -/
  pointOff : Apart (r 2 - 4176#64, 4176) (r 12, 36)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {v cell : Word} {s : CacheShape}
  {o : OutPoint} {r : Nat → Word} {m heap : Memory}

/-- The setting, the cache and the outpoint survive changes of the stack. -/
theorem FindSite.after (h : FindSite p lib H v s o cell r m)
    (changes : Changes [(r 2 - 4176#64, 4176)] m heap) :
    CoinSetting p lib H cell heap ∧ CacheAt p H v s heap ∧ OutPointAt p (r 12) o heap := by
  have stack := h.stack
  have step : Since H [] [(r 2 - 4176#64, 4176)] 0 m heap :=
    .changes changes (by simpa using h.stackTaken)
  exact ⟨h.setting.frozen (changes_frozen changes (by simpa using by region)),
    h.cache.through (F := []) step.plain (by simpa using fun a n mem => h.off (a, n) mem),
    h.point.copied (changes_copy changes (by simpa using h.pointOff))⟩

/-- The same facts for a goal about the later memory. -/
theorem FindSite.walks {P : Prop} (h : FindSite p lib H v s o cell r m)
    (changes : Changes [(r 2 - 4176#64, 4176)] m heap)
    (k : CoinSetting p lib H cell heap → CacheAt p H v s heap → OutPointAt p (r 12) o heap → P) :
    P := k (h.after changes).1 (h.after changes).2.1 (h.after changes).2.2

end BtcLean.Impl.ISA.RV64.Chain
