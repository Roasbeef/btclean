import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Fault
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Loop
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Site
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.ScriptSizes

/-!
# The amount of one input in `CheckTxInputs`

Checked claims:

* `feeNext`: the function rejects an amount or a sum out of range. Otherwise it goes on.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent height : Nat} {m mid heap : Memory}

set_option maxRecDepth 65536 in
/-- The function adds the amount and goes to the next input. -/
theorem feeNext (site : FeeSite V r tx utxos height F m) (lt : i < tx.body.inputs.val.length)
    (start : readLE m (r 10) 8 = b) {coin : Coin}
    (found : utxos.lookup tx.body.inputs.val[i].prevout = some coin)
    (loop : FeeLoopRegs i (firstValue utxos tx i) r u) (u11 : u 11 = coin.output.value.toBitVec)
    (low : firstValue utxos tx i ≤ Consensus.maxMoney)
    (mature : FirstMature utxos tx height (i + 1))
    (saved : FeeSaved p lib cell r heap) (flag : Flagged r 1#64 heap)
    (now : Watching V (r 2 - 66384#64, 66384) (r 12) utxos F m
      (tx.body.inputs.val.length * V.cost + (i + 1) * V.cost) F' heap) :
    Leads p lib ⟨coreRV64CheckTxInputsBase + 230#64, u, heap⟩ fun t =>
      (∃ fault, FeeRefused V lib cell r tx utxos height F m fault t) ∨
      FeeSummed V lib cell r tx utxos height F m t ∨
      i + 1 < tx.body.inputs.val.length ∧
        FeeLoop V lib cell r b tx utxos height F m (i + 1) t := by
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  have count := site.count
  have most : (i + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  have next := firstValue_next lt found
  have mono := firstValue_mono (utxos := utxos) (tx := tx) (show i + 1 ≤ _ from lt)
  have amount : coin.output.value.toBitVec = BitVec.ofNat 64 coin.output.value.toNat := by simp
  have small := coin.output.value.toNat_lt
  rw [amount] at u11
  have stop (x : Nat → Word) (regs : FeeRegs r x)
      (over : ¬firstValue utxos tx (i + 1) ≤ Consensus.maxMoney) :
      ∃ fault, FeeRefused V lib cell r tx utxos height F m fault
        ⟨coreRV64CheckTxInputsBase + 236#64, x, heap⟩ :=
    ⟨.range, ⟨rfl, regs, saved, F', trivial, now.less (by omega)⟩, fun ok => over (mono.trans ok)⟩
  obtain ⟨⟨u2, u8, u19, u23, kept⟩, u25, u9, u18, u20, u21, u22, u24, u26, u27⟩ := id loop
  obtain ⟨⟨shown, fixed⟩, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : s = b := by rw [← first, begin_, start]
  have code' := saved.code .checkTxInputs
  rv_run code' 236
  rw [toNat_small (by omega), toNat_small (by omega)]
  have regs (x : Nat → Word) (same : Keeps [2, 3, 4, 8, 19, 23] x u) : FeeRegs r x := by
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  by_cases one : coin.output.value.toNat ≤ Consensus.maxMoney
  · rw [ite_eq_left one]
    rv_run code' 236
    rw [← BitVec.ofNat_add, ← next, toNat_small (by omega), toNat_small (by omega)]
    by_cases two : firstValue utxos tx (i + 1) ≤ Consensus.maxMoney
    · rw [ite_eq_right (by omega)]
      rv_run code' 186 1196
      rw [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
        (n := tx.body.inputs.val.length) (by decide) (by omega),
        show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add ..).symm,
        sext_word (by omega), up_down (by omega), toNat_small (by omega), toNat_small (by omega)]
      by_cases more : i + 1 < tx.body.inputs.val.length
      · rw [ite_eq_right (by omega)]
        refine .done (.inr (.inr ⟨more, rfl, ?_, by rv_fact, by rv_fact, two, mature, saved, flag,
          F', now⟩))
        refine ⟨regs _ (by dsimp only; rv_keeps), by rv_fact, by rv_fact, by rv_fact, by rv_fact,
          by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
      · rw [ite_eq_left (by omega)]
        have eq : tx.body.inputs.val.length = i + 1 := by omega
        refine .done (.inr (.inl ⟨rfl, regs _ (by dsimp only; rv_keeps), saved,
          F', ⟨flag, by rv_fact, ?_, ?_, ?_⟩, now.less (by omega)⟩))
        · rw [eq]
          rv_fact
        · rw [eq]
          exact two
        · rw [eq]
          exact mature
    · rw [ite_eq_left (by omega)]
      exact .done (.inl (stop _ (regs _ (by rv_keeps)) two))
  · rw [ite_eq_right one]
    exact .done (.inl (stop _ (regs _ (by rv_keeps)) (by omega)))

end BtcLean.Impl.ISA.RV64.Chain
