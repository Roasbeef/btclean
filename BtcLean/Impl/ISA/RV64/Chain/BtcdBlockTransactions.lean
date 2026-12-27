import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.BlockImages.BtcdMerkleRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # btcd's Block.Transactions on RV64

  The method makes a btcutil.Tx for each transaction of the block at its first
  call. Later calls return the same slice.

  Checked claims:
  * `leads_blockTransactions`: a later call returns the slice.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- The slice is complete, and the method returns it. -/
theorem leads_blockTransactions (code : Linked G.p BtcdMerkleRV64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 88) 0) (at_ : BlockBoxAt G S (r 10) b) :
    Leads G.p G.lib ⟨btcdRV64BlockTransactionsBase, r, m⟩
      (Returned G ⟨btcdRV64BlockTransactionsBase, r, m⟩ [] 0 fun q _ =>
        q 10 = S.data (r 10 + 72#64) ∧ q 11 = BitVec.ofNat 64 b.txs.val.length ∧
          ∃ cap, q 12 = BitVec.ofNat 64 cap ∧ b.txs.val.length ≤ cap ∧ cap < 2 ^ 63) := by
  have shown := at_.shown
  have own := at_.own'
  have flag := at_.complete
  have len := at_.count.len
  obtain ⟨cap, space, fit, small⟩ := at_.count.room
  simp only [BitVec.add_assoc, addLiterals] at len space
  go_start 88
  go_run
  go_return
  exact ⟨trivial, trivial, cap, rfl, fit, small⟩

end BtcLean.Impl.ISA.RV64.Chain
