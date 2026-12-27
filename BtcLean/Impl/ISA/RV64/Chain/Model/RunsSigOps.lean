import BtcLean.Impl.ISA.RV64.Chain.BtcdCountTx
import BtcLean.Impl.ISA.RV64.Chain.Model.ExistsTx

/-!
  # The assumptions about btcd's sigop count can hold

  The transaction lies at the address of the inputs, behind the structure btcutil.Tx that
  the function gets.

  Checked claims:
  * `runs_countTx`: CountSigOps returns the count of the consensus rules in this program.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide BlockRules

/-- CountSigOps returns, for each transaction with at most 500 scripts whose layout has at
most one megabyte. So its theorem says something. -/
theorem runs_countTx (tx : Tx) (small : (txBoxBytes 0x0f001000 tx).length ≤ 0x100000)
    (few : tx.body.inputs.val.length + tx.body.outputs.val.length ≤ 500)
    (short : ShortScripts tx) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory),
      Leads G.p G.lib ⟨btcdRV64CountTxBase, r, m⟩ (Returned G ⟨btcdRV64CountTxBase, r, m⟩ []
        (countCost G tx) fun q _ => q 10 = BitVec.ofNat 64 tx.legacySigOpCount) := by
  have small' : (txBoxBytes 0x0f001000 tx).toArray.size ≤ 0x100000 := by simpa using small
  have held := Holds.input_bytes small
  have first := held.left.number (by decide) (by decide)
  have tx' := held.right
  rw [le_length] at tx'
  refine ⟨simple, fun k => if k = 2 then 0x28000000#64 else if k = 27 then 0x0f000000#64 else
      if k = 10 then input else 0#64, Model.first (parts (txBoxBytes 0x0f001000 tx).toArray),
    leads_countTx simple_runtime simple_tokenLibrary (opcodes_loaded small') (jumps_linked small')
      (sigOps_linked small')
      (start_ready (images_fit small') guard_mem (show (0 : Word).toNat % 2 = 0 by decide) rfl
        ⟨show 0x20000000 + (0x1000 + 304) ≤ 0x28000000 by decide,
          show 0x28000000 ≤ 0x30000000 by decide, show 0x28000000 % 8 = 0 by decide⟩
        (by simp) (by simp) .nil ?_)
      (held.left.shown (by decide) (by simp)) (held.left.within (by simp)) ?_ short⟩
  · change 2 * 0x10000 * _ ≤ _
    refine (Nat.mul_le_mul_left _ few).trans ?_
    decide
  · change TxAt _ _ (Btcd.RiscV.readLE _ (BitVec.ofNat 64 0x0f001000) 8) tx
    rw [first]
    exact tx'.tx tx (by decide)

end BtcLean.Impl.ISA.RV64.Chain.Model
