import BtcLean.Impl.ISA.X86.Chain.Coins.FetchCoin

/-!
# Core's `CCoinsViewCache::HaveCoin` on x86-64

The function asks `FetchCoin` for the entry. The answer is true when there is an entry and its coin
is not spent.

Checked claims:

* `leads_haveCoin`: the machine code of `HaveCoin` tells whether the set of the view has a coin
  for the outpoint, when `FetchCoin` gives its entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Spread Through)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs : Word}
  {r : Nat → Word} {f : Flags} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint}
  {m m₀ : Memory}

/-- The result of `HaveCoin`: the view stands for the same set, and RAX tells whether it has the
coin. -/
def HaveCoinBack (V : CoinView p H) (r : Nat → Word) (f : Flags) (fs : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨coreAMD64HaveCoinBase, r, f, m, fs⟩ (F ++ [(r 4 - 65544#64, 65544)]) fun q heap =>
    Through H (V.room (r 7)) F [(r 4 - 65544#64, 65544)] V.cost m heap ∧ ∃ F', Spread H m F F' ∧
      V.holds (r 7) coins F' heap ∧ q 0 = if (coins.lookup o).isSome then 1#64 else 0#64

set_option maxRecDepth 65536 in
/-- `HaveCoin` works when `FetchCoin` does. -/
theorem leads_haveCoin (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m₀)
    (fetch : FetchesCoins V lib fs m₀) (later : Frozen (user p) m₀ m)
    (site : CoinSite V 65544 r coins F o m) :
    Leads p lib ⟨coreAMD64HaveCoinBase, r, f, m, fs⟩ (HaveCoinBack V r f fs coins F o m) := by
  have link := site.link
  have df := site.df
  have stack := site.stack
  have top := site.top
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := (code.frozen later) .haveCoin
  x_run code'
  refine leads_pause (known := fun mid => Changes [(r 4 - 32#64, 32)] m mid ∧
    readLE mid (r 4 - 32#64) 8 = 6952845#64 ∧
      readLE mid (r 4 - 16#64) 8 = readLE mid (fs + 40#64) 8)
        ⟨by region, by x_fact, by x_fact⟩ ?_
  rintro mid ⟨stores, ret, sg⟩
  refine leads_fetched host fetch later site stores ret (by x_side) sg (by x_fact) (by x_fact)
    (by x_fact) (by x_fact) (by x_fact) ?_
  clear stores ret sg code'
  intro q g out F' q4 kept df now sg back shown
  have code' := (code.frozen (later.trans now.same)) .haveCoin
  have finish (x : Nat → Word) (g : Flags) (x4 : x 4 = r 4 - 24#64) (kept : Keeps Wide.saved x r)
      (df : Forward x)
      (answer : (x 2).setWidth 32 = if (coins.lookup o).isSome then 1#32 else 0#32) :
      Leads p lib ⟨coreAMD64HaveCoinBase + 44#64, x, g, out, fs⟩
        (HaveCoinBack V r f fs coins F o m) := by
    replace now := fun _ : Unit => now
    x_run code'
    x_run code'
    refine handed_back (by x_fact) (by x_fact) (by x_fact) (by x_fact) (now ()).step.keeps
      ⟨(now ()).step.less (fun _ => V.room_less) (by omega), F', (now ()).grown, (now ()).view, ?_⟩
    simp only [↓readPut]
    rw [answer]
    split <;> rfl
  generalize q0 : q 0 = a at shown
  x_run code' 44
  rcases shown with ⟨zero, none⟩ | ⟨some, -, coin⟩
  · rw [ite_eq_left zero]
    refine finish _ _ (by x_fact) (by x_fact) (by x_fact) ?_
    rw [none]
    x_fact
    rfl
  rw [ite_eq_right some]
  cases found : coins.lookup o with
  | none =>
    rw [found] at coin
    obtain ⟨object, -, value⟩ := coin
    have object : Shown (reads p) 8 (a + 72#64, 48) := object
    have first : readLE out (a + 72#64) 8 = 18446744073709551615#64 := value
    x_run code' 44
    refine finish _ _ (by x_fact) (by x_fact) (by x_fact) ?_
    rw [found]
    x_fact
    rfl
  | some c =>
    rw [found] at coin
    obtain ⟨s, coin, -⟩ := coin
    have object : Shown (reads p) 8 (a + 72#64, 48) := coin.object
    have first := coin.value
    have unspent := coin.unspent
    generalize c.output.value.toBitVec = value at first unspent
    x_run code' 44
    refine finish _ _ (by x_fact) (by x_fact) (by x_fact) ?_
    rw [found]
    simp only [↓readPut]
    rw [ite_eq_right unspent]
    rfl

end BtcLean.Impl.ISA.X86.Chain
