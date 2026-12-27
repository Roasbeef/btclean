import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.FetchCoin
import BtcLean.Impl.ISA.RV64.Chain.Coins.Watching
import BtcLean.Impl.ISA.RV64.Chain.NameRegs

/-!
# Core's `CCoinsViewCache::AccessCoin` on RV64

The function returns the coin of the entry that `FetchCoin` finds. It returns the
static object `coinEmpty` when there is no entry.

Checked claims:

* `accessesCoins`: the machine code of `AccessCoin` gives the coin that the view stands
  for when `FetchCoin` gives its entry.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r : Nat → Word} {cell : Word} {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint}
  {m m₀ : Memory}

set_option maxRecDepth 65536 in
/-- `AccessCoin` works when `FetchCoin` does. -/
theorem accessesCoins (host : Host p lib cell m₀) (code : Linked p CoreCoinsRV64.image m₀)
    (fetch : FetchesCoins V lib m₀) : AccessesCoins V lib m₀ := by
  intro r coins F o m later site
  have stack := site.stack
  have code' := (code.frozen later) .accessCoin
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
  have w1 : w 1 = coreRV64AccessCoinBase + 24#64 := by subst regs'; rfl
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
  have code' := (code.frozen (later.trans now.same)) .accessCoin
  rw [w1]
  rv_run code'
  have finish (x : Nat → Word) (x2 : x 2 = r 2 - 32#64) (x8 : x 8 = cell)
      (kept : Keeps [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] x r)
      (coin : CoinShown p H F' (x 10) (coins.lookup o) out) :
      Leads p lib ⟨coreRV64AccessCoinBase + 32#64, x, out⟩ (AccessBack V r coins F o m) := by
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
      rw [← x10]
      exact coin
  rw [q10] at shown
  rcases shown with ⟨zero, none⟩ | ⟨some, coin⟩
  · rw [ite_eq_left zero]
    rv_run code' 32
    refine finish _ (by rv_fact) (by rv_fact) (by rv_keeps) ?_
    rw [none]
    exact V.empty now.view
  · rw [ite_eq_right some]
    refine finish _ (by rv_fact) (by rv_fact) (by rv_keeps) ?_
    exact coin

end BtcLean.Impl.ISA.RV64.Chain
