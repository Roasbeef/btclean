import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Fault
import BtcLean.Impl.ISA.X86.Chain.CheckInputs.Loop
import BtcLean.Impl.ISA.X86.Chain.RecordIndex

/-!
# The step to the next input in `CheckTxInputs` on x86-64

Checked claims:

* `feeNext`: the function adds the amount of a coin and compares the amount and the sum with
  the maximum.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FirstMature Watching add_sub_cancel_word count_rows firstValue
  firstValue_mono firstValue_next)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H} {fs b : Word}
  {r u : Nat → Word} {f g : Flags} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i height : Nat} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function adds the amount and goes to the next input. -/
theorem feeNext (site : FeeSite V r tx utxos height F m)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 7) 8 = b) {coin : Coin}
    (found : utxos.lookup tx.body.inputs.val[i].prevout = some coin)
    (loop : FeeLoopRegs i (firstValue utxos tx i) height r u)
    (u6 : u 6 = coin.output.value.toBitVec) (low : firstValue utxos tx i ≤ Consensus.maxMoney)
    (mature : FirstMature utxos tx height (i + 1)) (saved : FeeSaved p fs r m heap)
    (data : FeeLocal r heap)
    (now : Watching V (r 4 - 66344#64, 66344) (r 2) utxos F m
      (tx.body.inputs.val.length * V.cost + (i + 1) * V.cost) F' heap) :
    Leads p lib ⟨coreAMD64CheckTxInputsBase + 243#64, u, g, heap, fs⟩ fun t =>
      (∃ fault, FeeRefused V fs r tx utxos height F m fault t) ∨
      FeeSummed V fs r tx utxos height F m t ∨
      i + 1 < tx.body.inputs.val.length ∧ FeeLoop V fs r b tx utxos height F m (i + 1) t := by
  have max : Consensus.maxMoney = 2100000000000000 := by decide
  have count := site.count
  have stack := site.stack
  have most : (i + 1) * V.cost ≤ tx.body.inputs.val.length * V.cost := Nat.mul_le_mul_right _ lt
  have next := firstValue_next lt found
  have mono := firstValue_mono (utxos := utxos) (tx := tx) (show i + 1 ≤ _ from lt)
  have amount : coin.output.value.toBitVec = BitVec.ofNat 64 coin.output.value.toNat := by simp
  have small := coin.output.value.toNat_lt
  rw [amount] at u6
  have stop (x : Nat → Word) (g : Flags) (regs : FeeRegs r x)
      (over : ¬firstValue utxos tx (i + 1) ≤ Consensus.maxMoney) :
      ∃ fault, FeeRefused V fs r tx utxos height F m fault
        ⟨coreAMD64CheckTxInputsBase + 251#64, x, g, heap, fs⟩ :=
    ⟨.range, ⟨rfl, rfl, regs, saved, F', data.1, now.less (by omega)⟩,
      fun ok => over (mono.trans ok)⟩
  have ⟨⟨u4, u12, df⟩, u3, u5, u13, u14, u15⟩ := loop
  obtain ⟨state, flag⟩ := id data
  obtain ⟨shown, fixed⟩ := site.object.inputs.header.user
  obtain ⟨-, s, first, last, -, -⟩ := (site.object.frozen now.same).inputs
  have begin_ := (site.object.inputs.header.first now.same 8 (by decide)).trans start
  obtain rfl : s = b := first.symm.trans begin_
  replace now := fun _ : Unit => now
  have code' := saved.code .checkTxInputs
  x_run code' 136 251
  rw [← BitVec.ofNat_add, ← next, toNat_small (by omega)]
  have regs {x : Nat → Word} (x4 : x 4 = u 4) (x12 : x 12 = u 12) (dfx : Forward x) :
      FeeRegs r x := by constructor <;> x_fact
  refine leads_branch (fun one => ?_) fun one => ?_
  swap
  · exact .done (.inl (stop _ _ (regs (by x_fact) (by x_fact) (by x_fact)) (by omega)))
  x_run code' 251
  rw [toNat_small (by omega)]
  refine leads_branch (fun two => ?_) fun two => ?_
  · exact .done (.inl (stop _ _ (regs (by x_fact) (by x_fact) (by x_fact)) (by omega)))
  x_run code' 185 1728
  rw [next_index (by omega)]
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := tx.body.inputs.val.length) (by decide) (by omega)]
  have step : (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)).toNat = i + 1 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [step, toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have eq : tx.body.inputs.val.length = i + 1 := by omega
    x_run code' 1740
    refine .done (.inr (.inl ⟨rfl, rfl, regs (by x_fact) (by x_fact) (by x_fact), saved, F',
      ⟨by x_fact, by x_fact, by x_fact, ?_, ?_, ?_⟩, (now ()).less (by omega)⟩))
    · rw [eq]
      x_fact
    · rw [eq]
      omega
    · rw [eq]
      exact mature
  · exact .done (.inr (.inr ⟨by omega, rfl, rfl, ⟨regs (by x_fact) (by x_fact) (by x_fact),
      by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩, by x_fact, by x_fact, by omega,
      mature, saved, data, F', now ()⟩))

end BtcLean.Impl.ISA.X86.Chain
