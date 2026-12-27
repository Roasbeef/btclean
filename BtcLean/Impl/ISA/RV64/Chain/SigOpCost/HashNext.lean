import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashRegs

/-!
# The step to the next input in `GetP2SHSigOpCount`

Checked claims:

* `hashNext`: after an input the function returns the count, or it goes on with
  the next input.
* `found_coin`: the view of the spent coins has the coin of every input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The step to the next input. -/
theorem hashNext (site : CostSite V r (r 2 - 65648#64, 65648) tx utxos coins F m)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 10) 8 = b)
    (regs : HashRegs cell b i (sumFirst hashTerm coins tx (i + 1)) r u)
    (now : Viewing V lib cell r (r 2 - 65648#64, 65648) (r 11) utxos F m
      (sumFirst (hashRoom V) coins tx (i + 1)) F' heap) :
    Leads p lib ⟨coreRV64GetP2SHSigOpCountBase + 82#64, u, heap⟩ fun t =>
      HashBack V r utxos F (tx.sumOverInputs (hashRoom V) coins)
        (tx.sumOverInputs hashTerm coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧ HashLoop V lib cell r b tx utxos coins F m (i + 1) t := by
  obtain ⟨u2, u8, u9, u18, u19, u20, u21, u22, u24, kept⟩ := regs
  have count := site.count
  obtain ⟨⟨shown, fixed⟩, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : s = b := by rw [← first, begin_, start]
  have code' := now.saved.code .getP2SHSigOpCount
  rv_run code' 106 222
  rw [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := tx.body.inputs.val.length) (by decide) (by omega),
    show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
    sext_word (by omega), up_down (by omega), toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have total (f : List UInt8 → Coin → List (List UInt8) → Nat) :
        tx.sumOverInputs f coins = sumFirst f coins tx (i + 1) := by
      rw [← sumFirst_all, show tx.body.inputs.val.length = i + 1 by omega]
    rw [total, total]
    exact (hashEnd site.link site.stack now (Nat.le_refl _) (by rv_fact) (by rv_fact) (by rv_fact)
      (by rv_keeps)).mono fun _ => .inl
  · refine .done (.inr ⟨by omega, rfl, ?_, by rv_fact, by rv_fact, F', now⟩)
    constructor <;> (try dsimp only) <;> rv_fact

/-- The coin of an input that the view knows. -/
theorem found_coin (found : tx.inputCoins? utxos = some coins) (plain : ¬tx.Coinbase)
    (lt : i < tx.body.inputs.val.length) : ∃ coin, coins[i]? = some coin ∧
      utxos.lookup tx.body.inputs.val[i].prevout = some coin := by
  rw [Tx.inputCoins?, ite_eq_right plain, Tx.spentCoins?_eq_some_iff] at found
  have size := found.length_eq
  have lt' : i < coins.length := size ▸ lt
  exact ⟨coins[i], List.getElem?_eq_getElem lt', by simpa using found.get lt lt'⟩

end BtcLean.Impl.ISA.RV64.Chain
