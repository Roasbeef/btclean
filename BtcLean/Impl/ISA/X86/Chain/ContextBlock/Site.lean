import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Site
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Site

/-!
  # The type `Site`

  This type belongs to `Frame.lean`:
  the frame of ContextualCheckBlock of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt Flag FreshState HeaderAt TxsAt)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Committed)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (ManagerAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller of the check provides. RDI is the block, RSI the state, RDX the manager with
the parameters `P` at `a`, and RCX the entry of the previous block, the tip of the branch
`rest`. -/
structure Site (p : Permissions) (H : Heap (UserData p)) (P : ChainParams) (a : Word)
    (rest : Branch) (b : BtcLean.Block) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 17544#64, 17544)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 17544#64) 17552
  /-- The header of the block. -/
  header : HeaderAt (user p) (r 7) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt (user p) (r 7 + 80#64) b.txs.val m
  /-- The flag for a block with a valid commitment. -/
  flag : Flag (user p) H (r 7 + 105#64) (Committed b) m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 4 - 17544#64, 17552) (r 7 + 105#64, 1)
  /-- The manager. -/
  manager : ManagerAt (user p) (r 2) a P m
  /-- The previous block. -/
  tip : r 1 = rest.tip
  /-- The branch. -/
  branch : BranchAt (user p) rest m
  /-- The height of the block fits a signed number of 32 bits. -/
  low : rest.length < 2 ^ 31
  /-- The median time is not needed for the first block. -/
  first : rest = [] → 0 < P.scriptFlags.checkSequenceVerifyHeight
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 6) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 17544#64, 17552) (r 6, 72)
  /-- The flag is not in the state. -/
  flagState : Apart (r 6, 72) (r 7 + 105#64, 1)
  /-- The reason for the rejection of a lock time. -/
  finality : Literals p coreAMD64FinalityTextBase coreAMD64FinalityText m
  /-- The message for a wrong height. -/
  height : Literals p coreAMD64HeightTextBase coreAMD64HeightText m
  /-- The other texts for the rejections. -/
  body : Literals p coreAMD64BodyTextsBase coreAMD64BodyTexts m
  /-- The texts for the rejections of the witness commitment. -/
  texts : Literals p coreAMD64CommitmentTextsBase coreAMD64CommitmentTexts m
  /-- The formats for the messages about the witness commitment. -/
  formats : Literals p coreAMD64CommitmentFormatsBase coreAMD64CommitmentFormats m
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

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
