import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinBase
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheCoins
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheSwap
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Reserve

/-!
# A coin cache on top of another view

`CCoinsViewCache` has a table of entries and the address of the view below it. Its room is that
of the view below without the reserve for larger arrays of the table.

Checked claims:

* `CacheHolds.after`: the cache survives a step that leaves its ranges and those of the view below
  alone.
* `CacheHolds.room_after`: such a step uses up what it requests.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The room of the cache at `v` for further requests and further entries. -/
def cacheRoom {p : Permissions} {H : Heap (Data p)} (B : CoinBase p H) (v : Word) (m : Memory)
    (k : Nat) : Prop :=
  B.room (readLE m (v + 8#64) 8) m (k + reserve (readLE m (v + 400#64) 8).toNat) ∧
    (readLE m (v + 416#64) 8).toNat + k ≤ entryLimit

/-- The table of the virtual functions of the cache. The program never writes it. -/
def CacheVirtual (p : Permissions) (t : Word) (m : Memory) : Prop :=
  Shown p.readable 8 (t, 16) ∧ Fixed p.writable (t, 16) ∧ readLE m t 8 = coreRV64CacheGetCoinBase ∧
    readLE m (t + 8#64) 8 = coreRV64HaveCoinBase

/-- The cache at `v` with the shape `s` stands for `coins`. The view below is at `w`, stands for
`under` and has the ranges `G`. -/
structure CacheHolds (p : Permissions) (H : Heap (Data p)) (B : CoinBase p H) (v : Word)
    (coins : UtxoSet) (s : CacheShape) (w : Word) (under : UtxoSet) (G : List (Word × Nat))
    (m : Memory) : Prop where
  /-- The table of the entries. -/
  cache : CacheAt p H v s m
  /-- The coins. -/
  means : CacheCoins s coins under
  /-- The address of the view below. -/
  below : readLE m (v + 8#64) 8 = w
  /-- The view below. -/
  base : B.holds w under G m
  /-- It is apart from the cache. -/
  apart : ∀ f ∈ s.ranges v, ∀ g ∈ G, Apart f g
  /-- The virtual functions. -/
  virtual : CacheVirtual p (readLE m v 8) m

variable {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {S T G : List (Word × Nat)} {k : Nat}
  {m heap : Memory}

/-- The virtual functions stay. -/
theorem CacheVirtual.frozen {t : Word} (h : CacheVirtual p t m) (same : Frozen p m heap) :
    CacheVirtual p t heap := by
  obtain ⟨shown, fixed, one, two⟩ := h
  have copy := fixed_copy same fixed
  exact ⟨shown, fixed, (read_copied (copy_head copy (by omega))).trans one,
    (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans two⟩

/-- A room includes every smaller one. -/
theorem cacheRoom_less (room : cacheRoom B v m (k + 1)) : cacheRoom B v m k := by
  obtain ⟨room, few⟩ := room
  rw [Nat.add_right_comm] at room
  exact ⟨B.room_less _ room, by omega⟩

/-- The caller may use it for requests of its own. -/
theorem cacheRoom_heap (room : cacheRoom B v m k) : H.room m k :=
  room_fewer (B.room_heap room.1)

/-- The cache survives a step that leaves its ranges alone. -/
theorem CacheHolds.after (h : CacheHolds p H B v coins s w under G m)
    (step : Through H H.room S T k m heap) (same : Frozen p m heap)
    (off : ∀ q ∈ S ++ T, ∀ f ∈ s.ranges v ++ G, Apart q f) :
    CacheHolds p H B v coins s w under G heap := by
  have one : ∀ q ∈ S ++ T, ∀ f ∈ s.ranges v, Apart q f := fun q mem f inside =>
    off q mem f (List.mem_append_left _ inside)
  have copy : Copy m heap v v 456 := step.copy h.cache.taken fun q mem => one q mem _ (.head _)
  refine ⟨h.cache.through step one, h.means, ?_, B.after h.base step same
    fun q mem g inside => off q mem g (List.mem_append_right _ inside), h.apart, ?_⟩
  · exact (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans h.below
  · rw [read_copied (copy_head copy (k := 8) (by omega))]
    exact h.virtual.frozen same

/-- Such a step uses up what it requests. -/
theorem CacheHolds.room_after (h : CacheHolds p H B v coins s w under G m)
    (step : Through H H.room S T k m heap) (same : Frozen p m heap)
    (off : ∀ q ∈ S ++ T, ∀ f ∈ s.ranges v ++ G, Apart q f) (n : Nat)
    (room : cacheRoom B v m (n + k)) : cacheRoom B v heap n := by
  have copy : Copy m heap v v 456 := step.copy h.cache.taken fun q mem =>
    off q mem _ (.head _)
  obtain ⟨room, few⟩ := room
  refine ⟨?_, ?_⟩
  · rw [read_copied (copy_slice copy (o := 8) (k := 8) (by omega)),
      read_copied (copy_slice copy (o := 400) (k := 8) (by omega))]
    rw [h.below, Nat.add_right_comm] at room
    rw [h.below]
    exact B.room_after h.base step same
      (fun q mem g inside => off q mem g (List.mem_append_right _ inside)) _ room
  · rw [read_copied (copy_slice copy (o := 416) (k := 8) (by omega))]
    omega

end BtcLean.Impl.ISA.RV64.Chain
