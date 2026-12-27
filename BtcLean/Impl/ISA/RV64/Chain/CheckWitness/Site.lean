import BtcLean.Consensus.BlockWitness
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.PrintedTexts

/-!
  # The type `Site`

  This type belongs to `Frame.lean`:
  the frame of CheckWitnessMalleation of Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The rule for a block that needs a commitment. -/
abbrev Committed (b : BtcLean.Block) : Prop := b.WitnessMalleationChecked 0 0

/-- What the caller of the check provides. A0 is the block and A2 the state. A1 tells whether
the block needs a commitment. -/
structure Site (p : Permissions) (H : Heap (Data p)) (segwit height : Nat) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16688#64, 16688)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 16688#64) 16688
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag for a block with a valid commitment. -/
  flag : Flag p H (r 10 + 105#64) (Committed b) m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 2 - 16688#64, 16688) (r 10 + 105#64, 1)
  /-- The commitment is needed from the activation height on. -/
  wanted : r 11 ≠ 0#64 ↔ segwit ≤ height
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 12) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 16688#64, 16688) (r 12, 72)
  /-- The flag is not in the state. -/
  flagState : Apart (r 12, 72) (r 10 + 105#64, 1)
  /-- The texts for the rejections. -/
  texts : Constant p coreRV64CommitmentTextsBase coreRV64CommitmentTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The first transaction has an input. -/
  spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []
  /-- The number of its outputs fits a signed number of 32 bits. -/
  short : ∀ tx ∈ b.txs.val.head?, tx.body.outputs.val.length < 2 ^ 31

end BtcLean.Impl.ISA.RV64.Chain.CheckWitness
