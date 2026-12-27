import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Site
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.ManagerAt

/-!
  # A call of ContextualCheckBlock in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- What the caller of the check provides. A0 is the block, A1 the state, A2 the manager with the
parameters `P` at `a`, and A3 the entry of the previous block, the tip of the branch `rest`. -/
structure Site (p : Permissions) (H : Heap (Data p)) (P : ChainParams) (a : Word)
    (rest : Branch) (b : BtcLean.Block) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 17488#64, 17488)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 17488#64) 17488
  /-- The header of the block. -/
  header : HeaderAt p (r 10) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag for a block with a valid commitment. -/
  flag : Flag p H (r 10 + 105#64) (CheckWitness.Committed b) m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 2 - 17488#64, 17488) (r 10 + 105#64, 1)
  /-- The manager. -/
  manager : ManagerAt p (r 12) a P m
  /-- The previous block. -/
  tip : r 13 = rest.tip
  /-- The branch. -/
  branch : BranchAt p rest m
  /-- The height of the block fits a signed number of 32 bits. -/
  low : rest.length < 2 ^ 31
  /-- The median time is not needed for the first block. -/
  first : rest = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 17488#64, 17488) (r 11, 72)
  /-- The flag is not in the state. -/
  flagState : Apart (r 11, 72) (r 10 + 105#64, 1)
  /-- The reason for the rejection of a lock time. -/
  finality : Constant p coreRV64FinalityTextsBase coreRV64FinalityTexts m
  /-- The other texts for the rejections. -/
  texts : Constant p coreRV64ContextTextsBase coreRV64ContextTexts m
  /-- The texts for the rejections of the witness commitment. -/
  commitment : Constant p coreRV64CommitmentTextsBase coreRV64CommitmentTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The block has a transaction. -/
  some : b.txs.val ≠ []
  /-- The first transaction has an input. -/
  spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []
  /-- The number of its outputs fits a signed number of 32 bits. -/
  short : ∀ tx ∈ b.txs.val.head?, tx.body.outputs.val.length < 2 ^ 31
  /-- The block is much smaller than the address space. -/
  small : b.weight < 2 ^ 62

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
