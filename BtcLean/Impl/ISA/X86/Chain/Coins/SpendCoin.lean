import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# What `CCoinsViewCache::SpendCoin` does for its callers on x86-64

The function takes a coin out of the cache and moves it into an object of its caller.

Checked claims:

* `leads_spend`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread TempCoin Through coinBlock)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs : Word} {r : Nat → Word} {f : Flags} {coins : UtxoSet} {F : List (Word × Nat)}
  {o : OutPoint} {coin : Coin} {m m₀ : Memory} {post : State → Prop}

/-- A call of `SpendCoin` for a coin that exists. It uses 65576 bytes of stack. The caller's
object is at RDX. -/
structure SpendSite {p : Permissions} {H : Heap (UserData p)} (V : CoinView p H)
    (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (coin : Coin)
    (m : Memory) : Prop extends CoinSite V 65576 r coins F o m where
  /-- The coin. -/
  found : coins.lookup o = some coin
  /-- The program may use the caller's object. -/
  object : Owned (reads p) (writes p) 8 (r 2, 48)
  /-- The object is in use. -/
  objectTaken : H.Owned m (r 2) 48
  /-- It is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 4 - 65576#64, 65584)], Apart q (r 2, 48)
  /-- Its script is empty. -/
  empty : readLE m (r 2 + 36#64) 4 = 0#64

/-- The result of `SpendCoin`: the view stands for the set without the coin, and the
caller's object holds it. The block of the script has left the view. -/
def SpendBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (coin : Coin) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64SpendCoinBase, r, f, m, fs⟩ (F ++ [(r 4 - 65576#64, 65576), (r 2, 48)])
    fun q heap => q 0 = 1#64 ∧
      Through H (V.room (r 7)) F [(r 4 - 65576#64, 65576), (r 2, 48)] V.cost m heap ∧
      ∃ F' d, Spread H m F (F' ++ coinBlock d coin) ∧ V.holds (r 7) (coins.erase o) F' heap ∧
        TempCoin (user p) H (r 2) coin d heap ∧ ∀ b ∈ coinBlock d coin, ∀ f ∈ F', Apart f b

/-- From the memory `m₀` on, the machine code of `SpendCoin` takes a coin out of the set
that the view stands for. -/
def SpendsCoins (V : CoinView p H) (lib : Library) (fs : Word) (m₀ : Memory) : Prop :=
  ∀ {r f coins F o coin m}, Frozen (user p) m₀ m → SpendSite V r coins F o coin m →
    Leads p lib ⟨coreAMD64SpendCoinBase, r, f, m, fs⟩ (SpendBack V r f fs coins F o coin m)

/-- It does so from any later memory on. -/
theorem SpendsCoins.frozen (h : SpendsCoins V lib fs m₀) (same : Frozen (user p) m₀ m) :
    SpendsCoins V lib fs m := fun later => h (same.trans later)

/-- A call of `SpendCoin` and the rest of its caller. -/
theorem leads_spend (spend : SpendsCoins V lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : SpendSite V r coins F o coin m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap F' d, q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Frozen (user p) m heap → q 0 = 1#64 →
      Through H (V.room (r 7)) F [(r 4 - 65576#64, 65576), (r 2, 48)] V.cost m heap →
      Spread H m F (F' ++ coinBlock d coin) → V.holds (r 7) (coins.erase o) F' heap →
      TempCoin (user p) H (r 2) coin d heap → (∀ b ∈ coinBlock d coin, ∀ f ∈ F', Apart f b) →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64SpendCoinBase, r, f, m, fs⟩ post := by
  refine leads_handed (spend later site) keep fun q g heap top kept df _ back same => ?_
  obtain ⟨one, step, F', d, new, view, moved, off⟩ := back
  exact k q g heap F' d top kept df same one step new view moved off

end BtcLean.Impl.ISA.X86.Chain
