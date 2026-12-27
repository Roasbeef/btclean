import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AddCoin.Start
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheHolds
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheTable
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.GetCoin.Source

/-!
# A coin cache as the view below another cache

Core has a stack of caches. A cache on top knows the one below as a `CoinBase`. The scripts of the
coins have at most 10000 bytes, because `AddCoin` leaves out longer ones. So one unit of the
allocator is enough for the copy of a script.

Checked claims:

* `cacheBaseAt`: a cache is a view that another cache can be on.
* `ShortCoins.erase`, `ShortCoins.insert`: the changes of the set keep the bound on the scripts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {coins : UtxoSet} {o : OutPoint} {c : Coin}

/-- Every script of the set is short. -/
def ShortCoins (coins : UtxoSet) : Prop :=
  ∀ o c, coins.lookup o = some c → c.output.scriptPubKey.code.val.length ≤ coinScriptLimit

/-- A smaller set has the bound too. -/
theorem ShortCoins.erase (h : ShortCoins coins) : ShortCoins (coins.erase o) := fun a c found => by
  by_cases eq : a = o
  · rw [eq, Finmap.lookup_erase] at found
    exact absurd found (by simp)
  · rw [Finmap.lookup_erase_ne eq] at found
    exact h a c found

/-- The set with a new coin has the bound if the coin is spendable. -/
theorem ShortCoins.insert (h : ShortCoins coins) (spend : c.isSpendable = true) :
    ShortCoins (coins.insert o c) := fun a d found => by
  by_cases eq : a = o
  · rw [eq, Finmap.lookup_insert] at found
    obtain rfl := Option.some.inj found
    exact (spendable_iff.mp spend).2
  · rw [Finmap.lookup_insert_of_ne _ eq] at found
    exact h a d found

/-- The cache at `v` stands for `coins`. The ranges are those of the cache and of the views
below. The virtual functions of the cache are at the addresses `slots`. -/
def CacheStands (p : Permissions) (H : Heap (Data p)) (slots : Word × Word) (B : CoinBase p H)
    (v : Word) (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) : Prop :=
  ShortCoins coins ∧ ∃ s w under G, F = s.ranges v ++ G ∧ CacheHolds p H slots B v coins s w under
    G m

/-- A cache on top of the views `B`, with `GetCoin` at the address `code`. -/
def cacheBaseAt (slots : Word × Word) (code : Word) (even : code.toNat % 2 = 0)
    (get : slots.1 = code) (B : CoinBase p H) : CoinBase p H where
  holds := CacheStands p H slots B
  taken := by
    rintro v coins F m ⟨-, s, w, under, G, rfl, holds⟩ f mem
    exact (List.mem_append.mp mem).elim (holds.cache.all_taken f) (B.taken holds.base f)
  after := by
    rintro v coins F S T k m heap ⟨short, s, w, under, G, rfl, holds⟩ step same off
    exact ⟨short, s, w, under, G, rfl, holds.after step same off⟩
  room := cacheRoom B
  room_less := fun _ room => cacheRoom_less room
  room_heap := cacheRoom_heap
  room_after := by
    rintro v coins F S T k m heap ⟨-, s, w, under, G, rfl, holds⟩ step same off
    exact holds.room_after step same off
  code := code
  even := even
  virtual := by
    rintro v coins F m ⟨-, s, w, under, G, rfl, holds⟩
    obtain ⟨shown, -, get', -⟩ := holds.virtual
    have object := holds.cache.object.toShown
    exact ⟨by region, by region, get'.trans get⟩
  cost := B.cost + 8

/-- A cache on top of the views `B`. -/
abbrev cacheBase (B : CoinBase p H) : CoinBase p H :=
  cacheBaseAt coreRV64CacheSlots coreRV64CacheGetCoinBase (by decide) rfl B

end BtcLean.Impl.ISA.RV64.Chain
