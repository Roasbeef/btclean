import BtcLean.Consensus.BlockStateless
import BtcLean.Impl.ISA.RV64.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.RV64.Chain.CheckMerkleRoot
import BtcLean.Impl.ISA.RV64.Chain.CheckTransaction

/-!
  # The type `Site`

  This type belongs to `Frame.lean`:
  the frame of CheckBlock in Core on RV64.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The proof of work of the header is valid. -/
abbrev Work (params : PowParams) (b : BtcLean.Block) : Prop :=
  params.checkProofOfWork b.header.hash b.header.bits = true

/-- All checks of a block that need no other data. -/
def Passed (params : PowParams) (b : BtcLean.Block) : Prop :=
  Work params b ∧ b.MerkleChecked ∧ checkBlockRule.check b = true

/-- What the caller of the check provides. A0 is the block, A1 the state and A2 the
parameters. A3 asks for the proof of work and A4 for the merkle root. -/
structure Site (p : Permissions) (H : Heap (Data p)) (params : PowParams)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 16752#64, 16752)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 16752#64) 16752
  /-- The header of the block. -/
  header : HeaderAt p (r 10) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag for a block that has passed all checks. -/
  passed : Flag p H (r 10 + 104#64) (Passed params b) m
  /-- The flag for the merkle root. -/
  rooted : Flag p H (r 10 + 106#64) b.MerkleChecked m
  /-- The flags are not on the stack. -/
  flagGap : Apart (r 2 - 16752#64, 16752) (r 10 + 104#64, 3)
  /-- The flags are not in the state. -/
  flagState : Apart (r 11, 72) (r 10 + 104#64, 3)
  /-- The parameters. -/
  params : PowParamsAt p (r 12) params m
  /-- The network has no signatures on its blocks. -/
  unsigned : Given p 1 (r 12 + 336#64, 1) ∧ readLE m (r 12 + 336#64) 1 = 0#64
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 16752#64, 16752) (r 11, 72)
  /-- The texts for the rejection of the header. -/
  headerTexts : Constant p coreRV64HeaderTextsBase coreRV64HeaderTexts m
  /-- The texts for the rejections of the merkle root. -/
  rootTexts : Constant p coreRV64RootTextsBase coreRV64RootTexts m
  /-- The texts for the rejections of a transaction. -/
  txTexts : Constant p coreRV64TransactionTextsBase coreRV64TransactionTexts m
  /-- The texts for the rejections of the block. -/
  texts : Constant p coreRV64BlockTextsBase coreRV64BlockTexts m
  /-- The inverses for the sizes of the records. -/
  inverses : Inverses p m
  /-- The maximum amount. -/
  money : MoneyLimit p m
  /-- The number of transactions is not too large for the merkle tree. -/
  few : 64 * b.txs.val.length ≤ largeLimit
  /-- The block is much smaller than the address space. -/
  small : b.strippedSize < 2 ^ 62

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
