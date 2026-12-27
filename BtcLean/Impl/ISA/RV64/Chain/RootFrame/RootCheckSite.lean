import BtcLean.Consensus.BlockMerkle
import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.RootFrame.Flag
import BtcLean.Impl.ISA.RV64.Chain.TextLength
import BtcLean.Impl.ISA.RV64.Chain.Texts

/-!
  # The type `RootCheckSite`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

/-- What the caller of the check provides. A0 is the block and A1 the state. -/
structure RootCheckSite (p : Permissions) (H : Heap (Data p)) (b : BtcLean.Block) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4624#64, 4624)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4624#64) 4624
  /-- The header of the block. -/
  header : HeaderAt p (r 10) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag of the block. -/
  flag : Flag p H (r 10 + 106#64) b.MerkleChecked m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 2 - 4624#64, 4624) (r 10 + 106#64, 1)
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 4624#64, 4624) (r 11, 72)
  /-- The texts of the rejections. -/
  texts : Constant p coreRV64RootTextsBase coreRV64RootTexts m
  /-- The number of transactions is not too large. -/
  small : 64 * b.txs.val.length ≤ largeLimit

end BtcLean.Impl.ISA.RV64.Chain
