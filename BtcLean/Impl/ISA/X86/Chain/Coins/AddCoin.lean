import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.CallSite

/-!
# What `CCoinsViewCache::AddCoin` does for its callers on x86-64

The function takes a coin object of its caller and puts the coin into the cache. The
cache keeps the block of the script, and the caller's object is left with an empty
script. A coin with an unspendable script is not added, and its object stays as it is.

The function throws an exception when the caller says that the outpoint is new and the
cache holds a coin for it, so the calls here need an outpoint without a coin.

Checked claims:

* `leads_addCall`: a call of the function and the rest of its caller.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinLeft Spread TempCoin Through coinBlock putCoin)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs : Word} {r : Nat → Word} {f : Flags} {coins : UtxoSet} {F : List (Word × Nat)}
  {o : OutPoint} {coin : Coin} {d : Word} {m m₀ : Memory} {post : State → Prop}

/-- A call of `AddCoin`. It uses 4504 bytes of stack. The caller's object is at RDX and the
flag `possible_overwrite` is the low byte of RCX. -/
structure AddCoinSite {p : Permissions} {H : Heap (UserData p)} (V : CoinView p H)
    (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat)) (o : OutPoint) (coin : Coin)
    (d : Word) (m : Memory) : Prop extends CoinSite V 4504 r coins F o m where
  /-- The coin object of the caller. -/
  object : TempCoin (user p) H (r 2) coin d m
  /-- The object is apart from the view and from the stack. -/
  apart : ∀ q ∈ F ++ [(r 4 - 4504#64, 4512)], Apart q (r 2, 48)
  /-- So is the block of the script, which is also apart from the object. -/
  block : ∀ b ∈ coinBlock d coin, ∀ q ∈ F ++ [(r 4 - 4504#64, 4512), (r 2, 48)], Apart q b
  /-- The size of the script fits a signed number of 32 bits. -/
  small : coin.output.scriptPubKey.code.val.length + 29 < 2 ^ 31
  /-- The caller allows that a coin is replaced, or there is no coin. -/
  fresh : coin.isSpendable = true → (r 1).setWidth 8 ≠ 0#8 ∨ coins.lookup o = none

/-- The result of `AddCoin`: the view stands for the set with the coin. It may have taken
over the block of the script. -/
def AddBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (coin : Coin) (d : Word) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreAMD64AddCoinBase, r, f, m, fs⟩
    (F ++ coinBlock d coin ++ [(r 4 - 4504#64, 4504), (r 2, 48)]) fun _ heap =>
    Through H (V.room (r 7)) (F ++ coinBlock d coin)
      [(r 4 - 4504#64, 4504), (r 2, 48)] V.cost m heap ∧
      ∃ F', Spread H m (F ++ coinBlock d coin) F' ∧ V.holds (r 7) (putCoin coins o coin) F' heap ∧
        CoinLeft H (r 2) coin d F' heap

/-- From the memory `m₀` on, the machine code of `AddCoin` adds a coin to the set that the
view stands for. -/
def AddsCoins (V : CoinView p H) (lib : Library) (fs : Word) (m₀ : Memory) : Prop :=
  ∀ {r f coins F o coin d m}, Frozen (user p) m₀ m → AddCoinSite V r coins F o coin d m →
    Leads p lib ⟨coreAMD64AddCoinBase, r, f, m, fs⟩ (AddBack V r f fs coins F o coin d m)

/-- It does so from any later memory on. -/
theorem AddsCoins.frozen (h : AddsCoins V lib fs m₀) (same : Frozen (user p) m₀ m) :
    AddsCoins V lib fs m := fun later => h (same.trans later)

/-- A call of `AddCoin` and the rest of its caller. -/
theorem leads_addCall (add : AddsCoins V lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : AddCoinSite V r coins F o coin d m)
    (keep : ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem)
    (k : ∀ q g heap F', q 4 = r 4 + 8#64 → Keeps saved q r → Forward q →
      Frozen (user p) m heap →
      Through H (V.room (r 7)) (F ++ coinBlock d coin)
        [(r 4 - 4504#64, 4504), (r 2, 48)] V.cost m heap →
      Spread H m (F ++ coinBlock d coin) F' → V.holds (r 7) (putCoin coins o coin) F' heap →
      CoinLeft H (r 2) coin d F' heap → Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64AddCoinBase, r, f, m, fs⟩ post := by
  refine leads_handed (add later site) keep fun q g heap top kept df _ back same => ?_
  obtain ⟨step, F', new, view, left⟩ := back
  exact k q g heap F' top kept df same step new view left

end BtcLean.Impl.ISA.X86.Chain
