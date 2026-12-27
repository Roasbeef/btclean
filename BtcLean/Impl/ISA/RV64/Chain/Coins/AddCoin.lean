import BtcLean.Chainstate.Unspendable
import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CallSite
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# What `CCoinsViewCache::AddCoin` does for its callers

The function takes a coin object of its caller and puts the coin into the cache. The
cache keeps the block of the script, and the caller's object is left with an empty
script. A coin with an unspendable script is not added, and its object stays as it is.

The function throws an exception when the caller says that the outpoint is new and the
cache holds a coin for it, so the calls here need an outpoint without a coin.

Checked claims:

* `leads_addCall`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {coin : Coin}
  {d : Word} {m m₀ : Memory} {post : State → Prop}

/-- The set with one more coin. Coins with unspendable scripts are left out. -/
def putCoin (coins : UtxoSet) (o : OutPoint) (coin : Coin) : UtxoSet :=
  if coin.isSpendable then coins.insert o coin else coins

/-- A call of `AddCoin`. It uses 16384 bytes of stack. -/
structure AddCoinSite {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) (r : Nat → Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (coin : Coin) (d : Word)
    (m : Memory) : Prop extends CoinSite V 16384 r coins F o m where
  /-- The coin object of the caller. -/
  object : TempCoin p H (r 12) coin d m
  /-- The object is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 2 - 16384#64, 16384)], Apart q (r 12, 48)
  /-- So is the block of the script, which is also apart from the object. -/
  block : ∀ b ∈ coinBlock d coin, ∀ q ∈ F ++ [(r 2 - 16384#64, 16384), (r 12, 48)], Apart q b
  /-- The size of the script fits a signed number of 32 bits. -/
  small : coin.output.scriptPubKey.code.val.length + 29 < 2 ^ 31
  /-- The caller allows that a coin is replaced, or there is no coin. -/
  fresh : coin.isSpendable = true → r 13 ≠ 0#64 ∨ coins.lookup o = none

/-- What is left of the caller's coin object at `a`: a short script without a block, or
the old script with its block, which is not a part of the view `F`. -/
def CoinLeft (H : Heap (Data p)) (a : Word) (coin : Coin) (d : Word) (F : List (Word × Nat))
    (m : Memory) : Prop :=
  (∃ k ≤ 28, readLE m (a + 36#64) 4 = BitVec.ofNat 64 k) ∨
    ∃ k, k < 2 ^ 31 ∧ 28 < k ∧ readLE m (a + 36#64) 4 = BitVec.ofNat 64 k ∧
      ∃ b ∈ coinBlock d coin, readLE m (a + 8#64) 8 = b.1 ∧ H.block m b.1 b.2 ∧
        ∀ f ∈ F, Apart f b

/-- The result of `AddCoin`: the view stands for the set with the coin. It may have taken
over the block of the script. -/
def AddBack (V : CoinView p H) (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat))
    (o : OutPoint) (coin : Coin) (d : Word) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64AddCoinBase, r, m⟩
    (F ++ coinBlock d coin ++ [(r 2 - 16384#64, 16384), (r 12, 48)]) fun _ heap =>
    Through H (V.room (r 10)) (F ++ coinBlock d coin)
      [(r 2 - 16384#64, 16384), (r 12, 48)] V.cost m heap ∧
      ∃ F', Spread H m (F ++ coinBlock d coin) F' ∧ V.holds (r 10) (putCoin coins o coin) F' heap ∧
        CoinLeft H (r 12) coin d F' heap

/-- From the memory `m₀` on, the machine code of `AddCoin` adds a coin to the set that the
view stands for. -/
def AddsCoins (V : CoinView p H) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r coins F o coin d m}, Frozen p m₀ m → AddCoinSite V r coins F o coin d m →
    Leads p lib ⟨coreRV64AddCoinBase, r, m⟩ (AddBack V r coins F o coin d m)

/-- It does so from any later memory on. -/
theorem AddsCoins.frozen (h : AddsCoins V lib m₀) (same : Frozen p m₀ m) :
    AddsCoins V lib m := fun later => h (same.trans later)

/-- A call of `AddCoin` and the rest of its caller. -/
theorem leads_addCall (add : AddsCoins V lib m₀) (later : Frozen p m₀ m)
    (site : AddCoinSite V r coins F o coin d m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap F', q 2 = r 2 → Keeps CoreSha.saved q r → Frozen p m heap →
      Through H (V.room (r 10)) (F ++ coinBlock d coin)
        [(r 2 - 16384#64, 16384), (r 12, 48)] V.cost m heap →
      Spread H m (F ++ coinBlock d coin) F' → V.holds (r 10) (putCoin coins o coin) F' heap →
      CoinLeft H (r 12) coin d F' heap → Leads p lib ⟨r 1, q, heap⟩ post) :
    Leads p lib ⟨coreRV64AddCoinBase, r, m⟩ post := by
  refine leads_handed (add later site) keep fun q heap top kept _ back same => ?_
  obtain ⟨step, F', new, view, left⟩ := back
  exact k q heap F' top kept same step new view left

end BtcLean.Impl.ISA.RV64.Chain
