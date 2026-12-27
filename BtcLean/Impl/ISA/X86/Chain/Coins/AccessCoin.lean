import BtcLean.Impl.ISA.RV64.Chain.Coins.Through
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# What `CCoinsViewCache::AccessCoin` does for its callers on x86-64

The function returns the address of a coin object. The object belongs to the view
and stays valid until the next call that may change the view. An outpoint without
a coin gives an object with the amount -1.

Checked claims:

* `leads_access`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinShown Spread Through)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs : Word} {r : Nat → Word} {f : Flags} {coins : UtxoSet} {F : List (Word × Nat)}
  {o : OutPoint} {m m₀ : Memory} {post : State → Prop}

/-- The result of `AccessCoin`: the view stands for the same set, and the object at
RAX shows the coin. -/
def AccessBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64AccessCoinBase, r, f, m, fs⟩ (F ++ [(r 4 - 65544#64, 65544)]) fun q heap =>
    Through H (V.room (r 7)) F [(r 4 - 65544#64, 65544)] V.cost m heap ∧ ∃ F', Spread H m F F' ∧
      V.holds (r 7) coins F' heap ∧ CoinShown (user p) H F' (q 0) (coins.lookup o) heap

/-- From the memory `m₀` on, the machine code of `AccessCoin` gives the coin that the view
stands for. -/
def AccessesCoins (V : CoinView p H) (lib : Library) (fs : Word) (m₀ : Memory) : Prop :=
  ∀ {r f coins F o m}, Frozen (user p) m₀ m → CoinSite V 65544 r coins F o m →
    Leads p lib ⟨coreAMD64AccessCoinBase, r, f, m, fs⟩ (AccessBack V r f fs coins F o m)

/-- It does so from any later memory on. -/
theorem AccessesCoins.frozen (h : AccessesCoins V lib fs m₀) (same : Frozen (user p) m₀ m) :
    AccessesCoins V lib fs m := fun later => h (same.trans later)

/-- A call of `AccessCoin` and the rest of its caller. -/
theorem leads_access (access : AccessesCoins V lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : CoinSite V 65544 r coins F o m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap F', q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Frozen (user p) m heap →
      Through H (V.room (r 7)) F [(r 4 - 65544#64, 65544)] V.cost m heap → Spread H m F F' →
      V.holds (r 7) coins F' heap → CoinShown (user p) H F' (q 0) (coins.lookup o) heap →
      Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64AccessCoinBase, r, f, m, fs⟩ post := by
  refine leads_handed (access later site) keep fun q g heap top kept df _ back same => ?_
  obtain ⟨step, F', new, view, shown⟩ := back
  exact k q g heap F' top kept df same step new view shown

end BtcLean.Impl.ISA.X86.Chain
