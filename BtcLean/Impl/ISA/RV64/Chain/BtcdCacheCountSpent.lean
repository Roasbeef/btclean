import BtcLean.Impl.ISA.BlockImages.BtcdCacheRV64
import BtcLean.Impl.ISA.BlockRules.CoinRules
import BtcLean.Impl.ISA.RV64.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.RV64.Chain.Go.Resume

/-!
  # Counting the spent outputs of a block in btcd on RV64

  `countSpentOutputs` adds up the numbers of inputs of the transactions of a block, without the
  first one. btcd makes the slice of spent coins that large.

  Checked claims:
  * `leads_countSpent`: what `blockchain.countSpentOutputs` returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {B : BtcLean.Block}

/-- The step to the second element of a slice with room for two or more. It is stated by
itself, because `bv_decide` must not see the code images of the caller. -/
private theorem spent_step (cap : Nat) (two : 2 ≤ cap) (small : cap < 2 ^ 63) :
    BitVec.sshiftRight (0#64 - (BitVec.ofNat 64 cap + 18446744073709551615#64)) 63 &&& 8#64 =
      8#64 := by
  have low : (2#64 : Word) ≤ BitVec.ofNat 64 cap := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have high : BitVec.ofNat 64 cap < 9223372036854775808#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  generalize BitVec.ofNat 64 cap = c at *
  bv_decide

set_option maxRecDepth 65536 in
/-- The btcutil.Block is at X10. It has at least one transaction, or else the function panics. -/
theorem leads_countSpent (merkle : Linked G.p BtcdMerkleRV64.image m)
    (code : Linked G.p BtcdCacheRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (G.deep + 104) 0)
    (block : BlockBoxAt G S (r 10) B) (nonempty : B.txs.val ≠ [])
    (few : B.txs.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdRV64CacheCountSpentBase, r, m⟩
      (Returned G ⟨btcdRV64CacheCountSpentBase, r, m⟩ [(r 2 + 8#64, 8)] 0 fun q _ =>
        q 10 = BitVec.ofNat 64 (spendCount B)) := by
  go_start 16
  go_run
  go_call leads_blockTransactions (b := B) with q heap ⟨list, count, cap, capacity, fit, small⟩
  have at_ := block.shown
  have len : (↑B.txs : List Tx).length ≠ 0 := by simpa using nonempty
  go_run 0x56
  rw [ite_eq_right (by rw [BitVec.toNat_ofNat]; omega)]
  go_run 0x56
  have rows := block.txs
  generalize at_data : S.data (r 10 + 72#64) = d at *
  have total : spendCount B = ((↑B.txs : List Tx).tail.map (·.body.inputs.val.length)).sum := rfl
  have less : BitVec.ofNat 64 (↑B.txs : List Tx).length + 18446744073709551615#64 =
      BitVec.ofNat 64 ((↑B.txs : List Tx).length - 1) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [less]
  have next : 1 < (↑B.txs : List Tx).length →
      (BitVec.sshiftRight (0#64 - (BitVec.ofNat 64 cap + 18446744073709551615#64)) 63 &&& 8#64) +
        d = d + BitVec.ofNat 64 (8 * (0 + 1)) := fun two => by
    rw [spent_step cap (by omega) small, BitVec.add_comm]
  suffices loop : ∀ j i (q : Nat → Word), i + j = (↑B.txs : List Tx).length - 1 →
      q 2 = r 2 + 18446744073709551600#64 → q 27 = G.thread →
      q 6 = BitVec.ofNat 64 ((↑B.txs : List Tx).length - 1) → q 7 = BitVec.ofNat 64 i →
      q 8 = BitVec.ofNat 64
        (((↑B.txs : List Tx).tail.map (·.body.inputs.val.length)).take i).sum →
      (i + 1 < (↑B.txs : List Tx).length → q 5 = d + BitVec.ofNat 64 (8 * (i + 1))) →
      Leads G.p G.lib ⟨0x2dfc76#64, q, heap⟩
        (Returned G ⟨btcdRV64CacheCountSpentBase, r, m⟩ [(r 2 + 8#64, 8)] 0 fun q _ =>
          q 10 = BitVec.ofNat 64 (spendCount B)) by
    refine loop _ 0 _ (Nat.zero_add _) ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut, List.take_zero, List.sum_nil]
    · intro two
      simp only [↓readPut]
      exact next two
  intro j
  induction j with
  | zero =>
    intro i q eq top thread' at6 at7 at8 at5
    obtain rfl : i = (↑B.txs : List Tx).length - 1 := by omega
    go_run
    rw [ite_eq_right (lt_irrefl _)]
    go_run
    go_return
    rw [total, List.take_of_length_le (by simp)]
  | succ j ih =>
    intro i q eq top thread' at6 at7 at8 at5
    have lt : i + 1 < (↑B.txs : List Tx).length := by omega
    have first := at5 lt
    obtain ⟨shown, own, box⟩ := rows.at_ lt
    have boxShown := box.shown
    have boxOwn := box.own
    have msgShown := box.msg.shown
    have msgOwn := box.msg.own
    have inputs := box.msg.ins.len
    rw [slots_length] at inputs
    simp only [BitVec.add_assoc, addLiterals] at inputs
    go_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    go_run 0x56
    refine ih (i + 1) _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]; exact (BitVec.ofNat_add i 1).symm
    · simp only [↓readPut]
      have there : i < ((↑B.txs : List Tx).tail.map (·.body.inputs.val.length)).length := by
        rw [List.length_map, List.length_tail]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem there, List.getElem_map, List.getElem_tail,
        Option.toList_some, List.sum_append, List.sum_singleton, BitVec.ofNat_add]
    · intro _
      simp only [↓readPut]
      rw [Nat.mul_add 8 (i + 1) 1, BitVec.ofNat_add]

end BtcLean.Impl.ISA.RV64.Chain
