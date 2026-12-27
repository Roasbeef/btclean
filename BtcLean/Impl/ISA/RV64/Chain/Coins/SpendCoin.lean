import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CallSite
import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# What `CCoinsViewCache::SpendCoin` does for its callers

The function takes the coin of an outpoint out of the view and moves it into an object
of the caller. The block of the script moves along.

Checked claims:

* `leads_spend`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {coin : Coin}
  {m m₀ : Memory} {post : State → Prop}

/-- A call of `SpendCoin` for a coin that exists. It uses 65568 bytes of stack. -/
structure SpendSite {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) (r : Nat → Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (coin : Coin)
    (m : Memory) : Prop extends CoinSite V 65568 r coins F o m where
  /-- The coin. -/
  found : coins.lookup o = some coin
  /-- The program may use the caller's object. -/
  object : Owned p.readable p.writable 8 (r 12, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 12) 48
  /-- It is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 2 - 65568#64, 65568)], Apart q (r 12, 48)
  /-- Its script is empty. -/
  empty : readLE m (r 12 + 36#64) 4 = 0#64

/-- The result of `SpendCoin`: the view stands for the set without the coin, and the
caller's object holds it. The block of the script has left the view. -/
def SpendBack (V : CoinView p H) (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat))
    (o : OutPoint) (coin : Coin) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64SpendCoinBase, r, m⟩ (F ++ [(r 2 - 65568#64, 65568), (r 12, 48)])
    fun q heap => q 10 = 1#64 ∧
      Through H (V.room (r 10)) F [(r 2 - 65568#64, 65568), (r 12, 48)] V.cost m heap ∧
      ∃ F' d, Spread H m F (F' ++ coinBlock d coin) ∧ V.holds (r 10) (coins.erase o) F' heap ∧
        TempCoin p H (r 12) coin d heap ∧ ∀ b ∈ coinBlock d coin, ∀ f ∈ F', Apart f b

/-- From the memory `m₀` on, the machine code of `SpendCoin` takes a coin out of the set
that the view stands for. -/
def SpendsCoins (V : CoinView p H) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r coins F o coin m}, Frozen p m₀ m → SpendSite V r coins F o coin m →
    Leads p lib ⟨coreRV64SpendCoinBase, r, m⟩ (SpendBack V r coins F o coin m)

/-- It does so from any later memory on. -/
theorem SpendsCoins.frozen (h : SpendsCoins V lib m₀) (same : Frozen p m₀ m) :
    SpendsCoins V lib m := fun later => h (same.trans later)

/-- A call of `SpendCoin` and the rest of its caller. -/
theorem leads_spend (spend : SpendsCoins V lib m₀) (later : Frozen p m₀ m)
    (site : SpendSite V r coins F o coin m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap F' d, q 2 = r 2 → Keeps CoreSha.saved q r → Frozen p m heap → q 10 = 1#64 →
      Through H (V.room (r 10)) F [(r 2 - 65568#64, 65568), (r 12, 48)] V.cost m heap →
      Spread H m F (F' ++ coinBlock d coin) → V.holds (r 10) (coins.erase o) F' heap →
      TempCoin p H (r 12) coin d heap → (∀ b ∈ coinBlock d coin, ∀ f ∈ F', Apart f b) →
      Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨coreRV64SpendCoinBase, r, m⟩ post := by
  refine leads_handed (spend later site) keep fun q heap top kept _ back same => ?_
  obtain ⟨one, step, F', d, new, view, moved, off⟩ := back
  exact k q heap F' d top kept same one step new view moved off

end BtcLean.Impl.ISA.RV64.Chain
