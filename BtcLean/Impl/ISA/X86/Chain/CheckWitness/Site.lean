import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Site
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.Ruled

/-!
  # The type `Site`

  This type belongs to `Frame.lean`:
  the frame of CheckWitnessMalleation of Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Flag FreshState TxsAt)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Committed)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller of the check provides. RDI is the block and RDX the state. SIL tells whether
the block needs a commitment. -/
structure Site (p : Permissions) (H : Heap (UserData p)) (segwit height : Nat)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 16728#64, 16728)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 16728#64) 16736
  /-- The transactions of the block. -/
  txs : TxsAt (user p) (r 7 + 80#64) b.txs.val m
  /-- The flag for a block with a valid commitment. -/
  flag : Flag (user p) H (r 7 + 105#64) (Committed b) m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 4 - 16728#64, 16736) (r 7 + 105#64, 1)
  /-- The commitment is needed from the activation height on. -/
  wanted : (r 6).setWidth 8 ≠ 0#8 ↔ segwit ≤ height
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 2) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 16728#64, 16736) (r 2, 72)
  /-- The flag is not in the state. -/
  flagState : Apart (r 2, 72) (r 7 + 105#64, 1)
  /-- The texts for the reasons. -/
  texts : Literals p coreAMD64CommitmentTextsBase coreAMD64CommitmentTexts m
  /-- The formats for the messages. -/
  formats : Literals p coreAMD64CommitmentFormatsBase coreAMD64CommitmentFormats m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The first transaction has an input. -/
  spends : ∀ tx ∈ b.txs.val.head?, tx.body.inputs.val ≠ []
  /-- The number of its outputs fits a signed number of 32 bits. -/
  short : ∀ tx ∈ b.txs.val.head?, tx.body.outputs.val.length < 2 ^ 31

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
