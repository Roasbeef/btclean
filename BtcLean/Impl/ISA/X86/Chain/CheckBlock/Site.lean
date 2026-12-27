import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreDataAMD64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Site
import BtcLean.Impl.ISA.X86.Chain.Constant
import BtcLean.Impl.ISA.X86.Chain.Literals
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `Site`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Flag FreshState Given HeaderAt PowParamsAt TxsAt)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Passed)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- What the caller of the check provides. RDI is the block, RSI the state and RDX the
parameters. CL asks for the proof of work and R8B for the merkle root. -/
structure Site (p : Permissions) (H : Heap (UserData p)) (params : PowParams)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 16744#64, 16744)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 16744#64) 16752
  /-- The header of the block. -/
  header : HeaderAt (user p) (r 7) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt (user p) (r 7 + 80#64) b.txs.val m
  /-- The flag for a block that has passed all checks. -/
  passed : Flag (user p) H (r 7 + 104#64) (Passed params b) m
  /-- The flag for the merkle root. -/
  rooted : Flag (user p) H (r 7 + 106#64) b.MerkleChecked m
  /-- The flags are not on the stack. -/
  flagGap : Apart (r 4 - 16744#64, 16752) (r 7 + 104#64, 3)
  /-- The flags are not in the state. -/
  flagState : Apart (r 6, 72) (r 7 + 104#64, 3)
  /-- The parameters. -/
  params : PowParamsAt (user p) (r 2) params m
  /-- The network has no signatures on its blocks. -/
  unsigned : Given (user p) 1 (r 2 + 336#64, 1) ∧ readLE m (r 2 + 336#64) 1 = 0#64
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 6) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 4 - 16744#64, 16752) (r 6, 72)
  /-- The texts for the rejection of the header. -/
  headerTexts : Literals p coreAMD64HeaderTextsBase coreAMD64HeaderTexts m
  /-- The texts for the rejections of the merkle root. -/
  rootTexts : Literals p coreAMD64RootTextsBase coreAMD64RootTexts m
  /-- The texts for the rejections of a transaction. -/
  txTexts : Constant p coreAMD64TransactionTextsBase coreAMD64TransactionTexts m
  /-- The start of the text for equal inputs. -/
  repeated : Constant p coreAMD64RepeatedTextBase coreAMD64RepeatedText m
  /-- The texts for the rejections of the block. -/
  texts : Literals p coreAMD64BlockTextsBase coreAMD64BlockTexts m
  /-- The format for the message about a transaction. -/
  format : Literals p coreAMD64TransactionFormatBase coreAMD64TransactionFormat m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The block is much smaller than the address space. -/
  small : b.strippedSize < 2 ^ 62

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
