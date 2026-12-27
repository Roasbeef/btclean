import BtcLean.Impl.ISA.BlockImages.BtcdCacheAMD64
import BtcLean.Impl.ISA.BlockRules.CoinRules
import BtcLean.Impl.ISA.X86.Chain.BtcdBlockTransactions
import BtcLean.Impl.ISA.X86.Chain.Go.Resume
import BtcLean.Impl.ISA.X86.Chain.Go.Scaled

/-!
  # Counting the spent outputs of a block in btcd on x86-64

  `countSpentOutputs` adds up the numbers of inputs of the transactions of a block, without the
  first one. btcd makes the slice of spent coins that large.

  Checked claims:
  * `leads_countSpent`: what `blockchain.countSpentOutputs` returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {B : BtcLean.Block}
  {f : Flags} {fs : Word}

/-- The step to the second element of a slice with room for two or more. It is stated by
itself, because `bv_decide` must not see the code images of the caller. -/
private theorem spent_step (cap : Nat) (two : 2 ≤ cap) (small : cap < 2 ^ 63) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.sshiftRight
      (-(BitVec.ofNat 64 cap + 18446744073709551615#64)) 63) &&& 8#32) = 8#64 := by
  have low : (2#64 : Word) ≤ BitVec.ofNat 64 cap := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have high : BitVec.ofNat 64 cap < 9223372036854775808#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  generalize BitVec.ofNat 64 cap = c at *
  bv_decide

set_option maxRecDepth 65536 in
/-- The btcutil.Block is at RAX. It has at least one transaction, or else the function panics. -/
theorem leads_countSpent (merkle : Linked G.p BtcdMerkleAMD64.image m)
    (code : Linked G.p BtcdCacheAMD64.image m)
    (ready : Ready G S r m [] [] (G.deep + 112) 0)
    (block : BlockBoxAt G S (r 0) B) (nonempty : B.txs.val ≠ [])
    (few : B.txs.val.length < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64CacheCountSpentBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheCountSpentBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = BitVec.ofNat 64 (spendCount B)) := by
  xgo_start 16
  xgo_run
  xgo_call leads_blockTransactions (b := B) with q heap ⟨list, count, cap, capacity, fit, small⟩
  have at_ := block.shown
  have len : (↑B.txs : List Tx).length ≠ 0 := by simpa using nonempty
  xgo_run
  rw [ite_eq_right (by rw [BitVec.toNat_ofNat]; omega)]
  xgo_run 0x41
  have rows := block.txs
  generalize at_data : S.data (r 0 + 72#64) = d at *
  have total : spendCount B = ((↑B.txs : List Tx).tail.map (·.body.inputs.val.length)).sum := rfl
  have less : BitVec.ofNat 64 (↑B.txs : List Tx).length + 18446744073709551615#64 =
      BitVec.ofNat 64 ((↑B.txs : List Tx).length - 1) := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [less]
  have next : 1 < (↑B.txs : List Tx).length →
      BitVec.setWidth 64 (BitVec.setWidth 32 ((-(BitVec.ofNat 64 cap +
        18446744073709551615#64)).sshiftRight 63) &&& 8#32) + d = d + 8#64 := fun two => by
    rw [spent_step cap (by omega) small, BitVec.add_comm]
  suffices loop : ∀ j i (q : Nat → Word) (flags : Flags),
      i + j = (↑B.txs : List Tx).length - 1 →
      q 4 = r 4 + 18446744073709551600#64 → q 14 = G.thread → Forward q → q 46 = 0#64 →
      q 47 = 0#64 → q 2 = BitVec.ofNat 64 ((↑B.txs : List Tx).length - 1) →
      q 0 = BitVec.ofNat 64 i →
      q 3 = BitVec.ofNat 64
        (((↑B.txs : List Tx).tail.map (·.body.inputs.val.length)).take i).sum →
      (1 < (↑B.txs : List Tx).length → q 1 = d + 8#64) →
      Leads G.p G.lib ⟨0x7a5cc1#64, q, flags, heap, fs⟩
        (Returned G ⟨btcdAMD64CacheCountSpentBase, r, f, m, fs⟩ [] 0 fun q _ =>
          q 0 = BitVec.ofNat 64 (spendCount B)) by
    refine loop _ 0 _ _ (Nat.zero_add _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [Forward, ↓readPut]
      assumption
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
    intro i q flags eq top thread' forward' low' high' at2 at0 at3 at1
    obtain rfl : i = (↑B.txs : List Tx).length - 1 := by omega
    xgo_run
    rw [ite_eq_right (lt_irrefl _)]
    xgo_run
    xgo_return
    rw [total, List.take_of_length_le (by simp)]
  | succ j ih =>
    intro i q flags eq top thread' forward' low' high' at2 at0 at3 at1
    have lt : i + 1 < (↑B.txs : List Tx).length := by omega
    have first := at1 (by omega)
    obtain ⟨shown, own, box⟩ := rows.at_ lt
    replace shown : Shown (reads G.p) 8 _ := shown
    have boxShown : Shown (reads G.p) 8 _ := box.shown
    have boxOwn := box.own
    have msgShown : Shown (reads G.p) 8 _ := box.msg.shown
    have msgOwn := box.msg.own
    have inputs := box.msg.ins.len
    rw [slots_length] at inputs
    simp only [BitVec.add_assoc, addLiterals] at inputs
    have at_row : d + BitVec.ofNat 64 (8 * (i + 1)) = d + (8#64 + BitVec.ofNat 64 i <<< 3) := by
      rw [index_eight, Nat.mul_add, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (8 * i))]
    rw [at_row] at shown own boxShown boxOwn msgShown msgOwn inputs box
    xgo_run
    rw [ite_eq_left (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)]
    xgo_run 0x41
    refine ih (i + 1) _ _ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [Forward, ↓readPut]
      assumption
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
      exact (BitVec.ofNat_add i 1).symm
    · simp only [↓readPut]
      have there : i < ((↑B.txs : List Tx).tail.map (·.body.inputs.val.length)).length := by
        rw [List.length_map, List.length_tail]; omega
      rw [List.take_add_one, List.getElem?_eq_getElem there, List.getElem_map, List.getElem_tail,
        Option.toList_some, List.sum_append, List.sum_singleton, BitVec.ofNat_add]
    · intro _
      simp only [↓readPut]

end BtcLean.Impl.ISA.X86.Chain
