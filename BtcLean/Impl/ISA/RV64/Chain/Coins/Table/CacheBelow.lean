import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinBase
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Reserve
import BtcLean.Impl.ISA.RV64.Chain.Coins.ViewStep

/-!
# What a coin cache knows about the view below it

The object of `CCoinsViewCache` has the address of the view below it. The table of the entries
is apart from that view. The room of the cache is that of the view below without the reserve for
larger arrays of the table.

Checked claims:

* `CacheBelow.own`: the view below survives a step of the table.
* `cacheRoom_step`: the room after a step of the table.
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

/-- The first two virtual functions of the cache of the RV64 program, `GetCoin` and `HaveCoin`. -/
def coreRV64CacheSlots : Word × Word := (coreRV64CacheGetCoinBase, coreRV64HaveCoinBase)

/-- The table of the virtual functions of the cache. It starts with the functions `slots`. The
program never writes it. -/
def CacheVirtual (p : Permissions) (slots : Word × Word) (t : Word) (m : Memory) : Prop :=
  Shown p.readable 8 (t, 16) ∧ Fixed p.writable (t, 16) ∧ readLE m t 8 = slots.1 ∧
    readLE m (t + 8#64) 8 = slots.2

/-- The view below the cache at `v` is at `w`, stands for `under` and has the ranges `G`. The
cache has the ranges `F`. -/
structure CacheBelow (p : Permissions) (H : Heap (Data p))
    (slots : Word × Word) (B : CoinBase p H) (v w : Word)
    (under : UtxoSet) (F G : List (Word × Nat)) (m : Memory) : Prop where
  /-- The address of the view below. -/
  below : readLE m (v + 8#64) 8 = w
  /-- The view below. -/
  base : B.holds w under G m
  /-- It is apart from the cache. -/
  apart : ∀ f ∈ F, ∀ g ∈ G, Apart f g
  /-- The virtual functions of the cache. -/
  virtual : CacheVirtual p slots (readLE m v 8) m

variable {slots : Word × Word} {p : Permissions} {H : Heap (Data p)} {B : CoinBase p H}
  {v w : Word}
  {under : UtxoSet} {F F' G S : List (Word × Nat)} {c d : Nat} {m heap : Memory}

/-- The virtual functions stay. -/
theorem CacheVirtual.frozen {t : Word} (h : CacheVirtual p slots t m) (same : Frozen p m heap) :
    CacheVirtual p slots t heap := by
  obtain ⟨shown, fixed, one, two⟩ := h
  have copy := fixed_copy same fixed
  exact ⟨shown, fixed, (read_copied (copy_head copy (by omega))).trans one,
    (read_copied (copy_slice copy (o := 8) (k := 8) (by omega))).trans two⟩

/-- A step of the table leaves the view below alone. The first words of the object stay. -/
theorem CacheBelow.own (h : CacheBelow p H slots B v w under F G m)
    (step : Through H H.room F S c m heap) (same : Frozen p m heap) (spread : Spread H m F F')
    (low : Copy m heap v v 16) (off : ∀ q ∈ S, ∀ g ∈ G, Apart q g) :
    CacheBelow p H slots B v w under F' G heap ∧ ∀ k, B.room w m (k + c) → B.room w heap k := by
  have clear : ∀ q ∈ F ++ S, ∀ g ∈ G, Apart q g := List.forall_mem_append.mpr ⟨h.apart, off⟩
  refine ⟨⟨?_, B.after h.base step same clear, fun f mem g inside => ?_, ?_⟩,
    B.room_after h.base step same clear⟩
  · exact (read_copied (copy_slice low (o := 8) (k := 8) (by omega))).trans h.below
  · exact spread.apart (B.taken h.base g inside) (fun f mem => h.apart f mem g inside) f mem
  · rw [read_copied (copy_head low (k := 8) (by omega))]
    exact h.virtual.frozen same

/-- A room includes every smaller one. -/
theorem cacheRoom_less {k : Nat} (room : cacheRoom B v m (k + 1)) : cacheRoom B v m k := by
  obtain ⟨room, few⟩ := room
  rw [Nat.add_right_comm] at room
  exact ⟨B.room_less _ room, by omega⟩

/-- The caller may use it for requests of its own. -/
theorem cacheRoom_heap {k : Nat} (room : cacheRoom B v m k) : H.room m k :=
  room_fewer (B.room_heap room.1)

/-- The room after a step with `c` requests and at most `d` new entries. -/
theorem cacheRoom_step (one : readLE m (v + 8#64) 8 = w) (two : readLE heap (v + 8#64) 8 = w)
    (base : ∀ k, B.room w m (k + c) → B.room w heap k)
    (count : c + reserve (readLE heap (v + 400#64) 8).toNat ≤
      d + reserve (readLE m (v + 400#64) 8).toNat)
    (size : (readLE heap (v + 416#64) 8).toNat ≤ (readLE m (v + 416#64) 8).toNat + d) (k : Nat)
    (room : cacheRoom B v m (k + d)) : cacheRoom B v heap k := by
  obtain ⟨room, few⟩ := room
  refine ⟨?_, by omega⟩
  rw [two]
  rw [one] at room
  refine base _ (rooms_fewer (R := B.room w) (fun _ _ => B.room_less _)
    (n := d + reserve (readLE m (v + 400#64) 8).toNat -
      (c + reserve (readLE heap (v + 400#64) 8).toNat)) ?_)
  rwa [show k + reserve (readLE heap (v + 400#64) 8).toNat + c +
    (d + reserve (readLE m (v + 400#64) 8).toNat -
      (c + reserve (readLE heap (v + 400#64) 8).toNat)) =
        k + d + reserve (readLE m (v + 400#64) 8).toNat by omega]

end BtcLean.Impl.ISA.RV64.Chain
