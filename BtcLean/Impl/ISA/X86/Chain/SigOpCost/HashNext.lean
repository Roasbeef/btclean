import BtcLean.Impl.ISA.RV64.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.HashRegs

/-!
# The step to the next input in `GetP2SHSigOpCount` on x86-64

Checked claims:

* `record_offset`: the code computes the offset of a record with shifts.
* `next_index`: the step of an index in a register of 32 bits.
* `hashNext`: after an input the function returns the count, or it goes on with
  the next input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core.Count (zx)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (add_sub_cancel_word count_rows hashRoom hashTerm sumFirst
  sumFirst_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r u : Nat → Word} {f g : Flags} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i : Nat} {m heap : Memory}

/-- The offset of the record `i`. -/
theorem record_offset (i : Nat) : (BitVec.ofNat 64 i + (BitVec.ofNat 64 i +
    BitVec.ofNat 64 i <<< 1) <<< 2) <<< 3 = BitVec.ofNat 64 (104 * i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The step of an index of 32 bits. -/
theorem next_index (small : i + 1 < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)) =
      BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The step to the next input. -/
theorem hashNext (host : Host p lib fs) (site : CostSite V r 65640 tx utxos coins F m)
    (lt : i < tx.body.inputs.val.length) (start : readLE m (r 7) 8 = b) (regs : HashRegs i r u)
    (count : readLE heap (r 4 - 76#64) 4 = zx (word (sumFirst hashTerm coins tx (i + 1))))
    (now : Viewing V fs r 65640 (r 6) utxos F m
      (sumFirst (hashRoom V) coins tx (i + 1)) F' heap) :
    Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase + 96#64, u, g, heap, fs⟩ fun t =>
      HashBack V r f fs utxos F (tx.sumOverInputs (hashRoom V) coins)
        (tx.sumOverInputs hashTerm coins) m t ∨
      i + 1 < tx.body.inputs.val.length ∧ HashLoop V fs r b tx utxos coins F m (i + 1) t := by
  obtain ⟨u4, u13, u14, u15, u12, df⟩ := regs
  have small := site.count
  obtain ⟨header, s, first, last, room, rows⟩ := (site.object.frozen now.same).inputs
  have begin_ := site.object.inputs.header.first now.same 8 (by decide)
  obtain rfl : s = b := by rw [← first, begin_, start]
  clear begin_ rows
  obtain ⟨shown, fixed⟩ := header.user
  have code' := now.saved.code .getP2SHSigOpCount
  x_run code' 288 132
  rw [next_index (by omega)]
  simp only [add_sub_cancel_word, count_rows (k := 13) (i := 5675921253449092805)
    (n := tx.body.inputs.val.length) (by decide) (by omega)]
  have next : (BitVec.setWidth 32 (BitVec.ofNat 64 i + 1#64)).toNat = i + 1 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [next, toNat_small (by omega)]
  refine leads_branch (fun yes => ?_) fun no => ?_
  · have total (f : List UInt8 → Coin → List (List UInt8) → Nat) :
        tx.sumOverInputs f coins = sumFirst f coins tx (i + 1) := by
      rw [← sumFirst_all, show tx.body.inputs.val.length = i + 1 by omega]
    rw [total, total]
    exact (hashEnd host site now (Nat.le_refl _) (by x_fact) (by x_fact) count).mono fun _ => .inl
  · refine .done (.inr ⟨by omega, rfl, rfl, ?_, by x_fact, by x_fact, count, F', now⟩)
    constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
