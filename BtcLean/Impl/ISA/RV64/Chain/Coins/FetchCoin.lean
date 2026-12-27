import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.CallSite
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
# What `CCoinsViewCache::FetchCoin` does for its callers

The function returns the address of an entry of the cache. It loads the entry from the
view below when it is not in the cache. The coin of the entry follows its first 72
bytes. An outpoint without a coin gives a null pointer, or an entry whose coin has the
amount -1.

Checked claims:

* `leads_fetch`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {m m₀ : Memory}
  {post : State → Prop}

/-- The entry at `a` shows the result of a lookup. -/
def EntryShown (p : Permissions) (H : Heap (Data p)) (F : List (Word × Nat)) (a : Word)
    (found : Option Coin) (m : Memory) : Prop :=
  a = 0#64 ∧ found = none ∨ a ≠ 0#64 ∧ CoinShown p H F (a + 72#64) found m

/-- The result of `FetchCoin`: the view stands for the same set, and the entry at
A0 shows the coin. -/
def FetchBack (V : CoinView p H) (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat))
    (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64FetchCoinBase, r, m⟩ (F ++ [(r 2 - 65504#64, 65504)]) fun q heap =>
    Through H (V.room (r 10)) F [(r 2 - 65504#64, 65504)] V.cost m heap ∧ ∃ F', Spread H m F F' ∧
      V.holds (r 10) coins F' heap ∧ EntryShown p H F' (q 10) (coins.lookup o) heap

/-- From the memory `m₀` on, the machine code of `FetchCoin` gives the entry of a coin that
the view stands for. -/
def FetchesCoins (V : CoinView p H) (lib : Library) (m₀ : Memory) : Prop :=
  ∀ {r coins F o m}, Frozen p m₀ m → CoinSite V 65504 r coins F o m →
    Leads p lib ⟨coreRV64FetchCoinBase, r, m⟩ (FetchBack V r coins F o m)

/-- It does so from any later memory on. -/
theorem FetchesCoins.frozen (h : FetchesCoins V lib m₀) (same : Frozen p m₀ m) :
    FetchesCoins V lib m := fun later => h (same.trans later)

/-- A call of `FetchCoin` and the rest of its caller. -/
theorem leads_fetch (fetch : FetchesCoins V lib m₀) (later : Frozen p m₀ m)
    (site : CoinSite V 65504 r coins F o m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem)
    (k : ∀ q heap F', q 2 = r 2 → Keeps CoreSha.saved q r → Frozen p m heap →
      Through H (V.room (r 10)) F [(r 2 - 65504#64, 65504)] V.cost m heap → Spread H m F F' →
      V.holds (r 10) coins F' heap → EntryShown p H F' (q 10) (coins.lookup o) heap →
      Leads p lib ⟨r 1, q, heap⟩ post) : Leads p lib ⟨coreRV64FetchCoinBase, r, m⟩ post := by
  refine leads_handed (fetch later site) keep fun q heap top kept _ back same => ?_
  obtain ⟨step, F', new, view, shown⟩ := back
  exact k q heap F' top kept same step new view shown

end BtcLean.Impl.ISA.RV64.Chain
