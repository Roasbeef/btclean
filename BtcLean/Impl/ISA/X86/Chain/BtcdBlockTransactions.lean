import BtcLean.Impl.ISA.BlockImages.BtcdMerkleAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # btcd's Block.Transactions on x86-64

  The method makes a btcutil.Tx for each transaction of the block at its first
  call. Later calls return the same slice.

  Checked claims:
  * `leads_blockTransactions`: a later call returns the slice.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {f : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- The slice is complete, and the method returns it. -/
theorem leads_blockTransactions (code : Linked G.p BtcdMerkleAMD64.image m) {b : BtcLean.Block}
    (ready : Ready G S r m [] [] (G.deep + 88) 0) (at_ : BlockBoxAt G S (r 0) b) :
    Leads G.p G.lib ⟨btcdAMD64BlockTransactionsBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64BlockTransactionsBase, r, f, m, fs⟩ [] 0 fun q _ =>
        q 0 = S.data (r 0 + 72#64) ∧ q 3 = BitVec.ofNat 64 b.txs.val.length ∧
          ∃ cap, q 1 = BitVec.ofNat 64 cap ∧ b.txs.val.length ≤ cap ∧ cap < 2 ^ 63) := by
  have shown := at_.shown
  have own := at_.own'
  have flag := at_.complete
  have len := at_.count.len
  obtain ⟨cap, space, fit, small⟩ := at_.count.room
  simp only [BitVec.add_assoc, addLiterals] at len space
  xgo_start 80
  xgo_run
  xgo_return
  exact ⟨trivial, trivial, cap, rfl, fit, small⟩

end BtcLean.Impl.ISA.X86.Chain
