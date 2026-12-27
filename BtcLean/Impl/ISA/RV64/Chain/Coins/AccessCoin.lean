import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CallSite
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# What `CCoinsViewCache::AccessCoin` does for its callers

The function returns the address of a coin object. The object belongs to the view
and stays valid until the next call that may change the view. An outpoint without
a coin gives an object with the amount -1.

Checked claims:

* `leads_access`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {m m₀ : Memory}
  {post : State → Prop}

/-- The result of `AccessCoin`: the view stands for the same set, and the object at
A0 shows the coin. -/
def AccessBack (V : CoinView p H) (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat))
    (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64AccessCoinBase, r, m⟩ (F ++ [(r 2 - 65536#64, 65536)]) fun q heap =>
    Through H (V.room (r 10)) F [(r 2 - 65536#64, 65536)] V.cost m heap ∧ ∃ F', Spread H m F F' ∧
      V.holds (r 10) coins F' heap ∧ CoinShown p H F' (q 10) (coins.lookup o) heap

/-- From the memory `m₀` on, the machine code of `AccessCoin` gives the coin that the view
stands for. -/
def AccessesCoins (V : CoinView p H) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r coins F o m}, Frozen p m₀ m → CoinSite V 65536 r coins F o m →
    Leads p lib ⟨coreRV64AccessCoinBase, r, m⟩ (AccessBack V r coins F o m)

/-- It does so from any later memory on. -/
theorem AccessesCoins.frozen (h : AccessesCoins V lib m₀) (same : Frozen p m₀ m) :
    AccessesCoins V lib m := fun later => h (same.trans later)

/-- A call of `AccessCoin` and the rest of its caller. -/
theorem leads_access (access : AccessesCoins V lib m₀) (later : Frozen p m₀ m)
    (site : CoinSite V 65536 r coins F o m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap F', q 2 = r 2 → Keeps CoreSha.saved q r → Frozen p m heap →
      Through H (V.room (r 10)) F [(r 2 - 65536#64, 65536)] V.cost m heap → Spread H m F F' →
      V.holds (r 10) coins F' heap → CoinShown p H F' (q 10) (coins.lookup o) heap →
      Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨coreRV64AccessCoinBase, r, m⟩ post := by
  refine leads_handed (access later site) keep fun q heap top kept _ back same => ?_
  obtain ⟨step, F', new, view, shown⟩ := back
  exact k q heap F' top kept same step new view shown

end BtcLean.Impl.ISA.RV64.Chain
