import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# Core's `CCoinsViewCache::HaveCoin` on RV64

The function asks `FetchCoin` for the entry. The answer is true when there is an entry and its coin
is not spent.

Checked claims:

* `leads_haveCoin`: the machine code of `HaveCoin` tells whether the set of the view has a coin
  for the outpoint, when `FetchCoin` gives its entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {cell : Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint}
  {m m₀ : Memory}

/-- The result of `HaveCoin`: the view stands for the same set, and A0 tells whether it has the
coin. -/
def HaveCoinBack (V : CoinView p H) (r : Nat → Word) (coins : UtxoSet) (F : List (Word × Nat))
    (o : OutPoint) (m : Memory) : State → Prop :=
  Handed H ⟨coreRV64HaveCoinBase, r, m⟩ (F ++ [(r 2 - 65536#64, 65536)]) fun q heap =>
    Through H (V.room (r 10)) F [(r 2 - 65536#64, 65536)] V.cost m heap ∧ ∃ F', Spread H m F F' ∧
      V.holds (r 10) coins F' heap ∧ q 10 = if (coins.lookup o).isSome then 1#64 else 0#64

set_option maxRecDepth 65536 in
/-- `HaveCoin` works when `FetchCoin` does. -/
theorem leads_haveCoin (host : Host p lib cell m₀) (code : Linked p CoreCoinsRV64.image m₀)
    (fetch : FetchesCoins V lib m₀) (later : Frozen p m₀ m)
    (site : CoinSite V 65536 r coins F o m) :
    Leads p lib ⟨coreRV64HaveCoinBase, r, m⟩ (HaveCoinBack V r coins F o m) := by
  have stack := site.stack
  have code' := (code.frozen later) .haveCoin
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := host.frozen later
  rv_run code'
  refine leads_pause (known := fun mid => Changes [(r 2 - 32#64, 32)] m mid ∧
    readLE mid (r 2 - 8#64) 8 = r 1 ∧ readLE mid (r 2 - 16#64) 8 = r 8 ∧
    readLE mid (r 2 - 24#64) 8 = readLE mid cell 8)
    ⟨by region, by rv_fact, by rv_fact, by rv_fact⟩ ?_
  rintro mid ⟨stores, s1, s8, sg⟩
  have part : Part (r 2 - 32#64, 32) (r 2 - 65536#64, 65536) := by region
  have same := changes_frozen (p := p) stores (by simpa using by region)
  have now := Watching.start (Q := (r 2 - 32#64, 32)) site.taken site.off site.view stores same part
  refine name_regs fun w regs' => ?_
  have w1 : w 1 = coreRV64HaveCoinBase + 24#64 := by subst regs'; rfl
  have w2 : w 2 = r 2 - 32#64 := by subst regs'; rv_fact
  have w10 : w 10 = r 10 := by subst regs'; rv_fact
  have w11 : w 11 = r 11 := by subst regs'; rv_fact
  have w8 : w 8 = cell := by subst regs'; rv_fact
  have kept : Keeps [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] w r := by
    subst regs'
    rv_keeps
  clear regs'
  have below : w 2 - 65504#64 = r 2 - 65536#64 := by rw [w2, BitVec.sub_sub]; rfl
  have low : Part (r 2 - 65536#64, 65504) (r 2 - 65536#64, 65536) := by region
  refine leads_fetch (fetch.frozen later) same (site.next stores same part (by rw [w1]; decide)
    (by rw [below]; exact low) (by rw [below]; region) w10 w11) keep ?_
  intro q out F' q2 kept' still step grown view shown
  rw [below, w10] at step
  rw [w10] at view
  have copy : Copy mid out (r 2 - 32#64) (r 2 - 32#64) 32 :=
    now.copy step part (by simpa using by region)
  have guardCopy := fixed_copy still guardFixed
  replace s1 : readLE out (r 2 - 8#64) 8 = r 1 := by rv_fact
  replace s8 : readLE out (r 2 - 16#64) 8 = r 8 := by rv_fact
  replace sg : readLE out (r 2 - 24#64) 8 = readLE out cell 8 := by rv_fact
  clear copy guardCopy
  replace now := now.access step still grown view (by simpa using low)
  have x2 : q 2 = r 2 - 32#64 := q2.trans w2
  have x8 : q 8 = cell := by rv_fact
  replace kept : Keeps [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q r := fun k mem =>
    (kept' k (by revert k; decide)).trans (kept k mem)
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ :=
    host.frozen (later.trans now.same)
  obtain ⟨a, q10⟩ : ∃ a, q 10 = a := ⟨_, rfl⟩
  clear stores same part below low w2 w8 w10 w11 kept' q2
  have code' := (code.frozen (later.trans now.same)) .haveCoin
  rw [w1]
  have finish (x : Nat → Word) (x2 : x 2 = r 2 - 32#64) (x8 : x 8 = cell)
      (kept : Keeps [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] x r)
      (answer : x 10 = if (coins.lookup o).isSome then 1#64 else 0#64) :
      Leads p lib ⟨coreRV64HaveCoinBase + 38#64, x, out⟩ (HaveCoinBack V r coins F o m) := by
    replace now := fun _ : Unit => now
    obtain ⟨a, x10⟩ : ∃ a, x 10 = a := ⟨_, rfl⟩
    rv_run code'
    rv_run code'
    refine handed_back site.link rfl ?_ ?_
      (now ()).step.keeps ⟨(now ()).step.less (fun _ => V.room_less) (by omega), F',
      (now ()).grown, (now ()).view, ?_⟩
    · rv_fact
    · rv_keeps
    · rv_fact
  rw [q10] at shown
  rcases shown with ⟨zero, none⟩ | ⟨some, -, coin⟩
  · rv_run code' 38
    rw [ite_eq_left zero]
    refine finish _ (by rv_fact) (by rv_fact) (by rv_keeps) ?_
    rw [none]
    exact (rfl : (0#64 : Word) = 0#64)
  cases found : coins.lookup o with
  | none =>
    rw [found] at coin
    obtain ⟨object, -, value⟩ := coin
    have first : readLE out (a + 72#64) 8 = 18446744073709551615#64 := value
    rv_run code' 38
    rw [ite_eq_right some]
    rv_run code' 38
    refine finish _ (by rv_fact) (by rv_fact) (by rv_keeps) ?_
    rw [found]
    exact (rfl : (0#64 : Word) = 0#64)
  | some c =>
    rw [found] at coin
    obtain ⟨s, coin, -⟩ := coin
    have object := coin.object
    have first := coin.value
    have unspent := coin.unspent
    generalize c.output.value.toBitVec = value at first unspent
    rv_run code' 38
    rw [ite_eq_right some]
    rv_run code' 38
    refine finish _ (by rv_fact) (by rv_fact) (by rv_keeps) ?_
    rw [found]
    rv_fact
    have more : 0 < (value + 1#64).toNat := by
      refine Nat.pos_of_ne_zero fun zero => unspent ?_
      have word : value + 1#64 = 0#64 := BitVec.eq_of_toNat_eq zero
      change value = 18446744073709551615#64
      bv_decide
    rw [ite_eq_left more]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
