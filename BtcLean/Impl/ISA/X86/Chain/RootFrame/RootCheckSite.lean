import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.RootFrame
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `RootCheckSite`

  This type belongs to `RootFrame.lean`:
  the frame of CheckMerkleRoot in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeaderAt TxsAt Flag FreshState)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller of the check provides. RDI is the block and RSI the state. -/
structure RootCheckSite (p : Permissions) (H : Heap (UserData p)) (b : BtcLean.Block)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4616#64, 4616)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 4616#64) 4624
  /-- The header of the block. -/
  header : HeaderAt (user p) (r 7) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt (user p) (r 7 + 80#64) b.txs.val m
  /-- The flag of the block. -/
  flag : Flag (user p) H (r 7 + 106#64) b.MerkleChecked m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 4 - 4616#64, 4624) (r 7 + 106#64, 1)
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 6) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 4616#64, 4624) (r 6, 72)
  /-- The texts of the rejections. -/
  texts : Literals p coreAMD64RootTextsBase coreAMD64RootTexts m
  /-- The number of transactions is not too large. -/
  small : 64 * b.txs.val.length ≤ largeLimit

end BtcLean.Impl.ISA.X86.Chain
