import BtcLean.Impl.ISA.BlockImages.CoreActiveRV64
import BtcLean.Impl.ISA.RV64.Chain.Coins.AlignedLibrary
import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoCalls
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover

/-!
  # The call of Core's `DisconnectTip` on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The room that the function needs. It requests one block of 168 bytes, and it calls 24
functions and one function for each evicted transaction. -/
def undoRoom (c most : Nat) : Nat := units 168 + 24 * c + most * c

/-- The registers and the memory at the entry of `DisconnectTip`. The active chain ends with the
entries `d` and `e`. The code is in the memory `m0`. -/
structure UndoEntry (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (cell : Word) (c most : Nat) (m0 : Memory) (r : Nat → Word)
    (m : Memory) (i : Stage) (V : ChainView) (R ts : List (Word × Nat)) (xs : List Word)
    (d e : Word) : Prop where
  /-- The host. -/
  host : Host p lib cell m0
  /-- The code of the chain selection. -/
  code : ChainCode p m0
  /-- The code of the function. -/
  act : Linked p CoreActiveRV64.image m0
  /-- The allocator. -/
  cover : TipCover p lib H
  /-- The allocator for aligned blocks. -/
  aligned : lib.Covers (alignedLibrary H)
  /-- The other functions. -/
  calls : UndoCalls p lib H C K T m0 c most
  /-- The node, the stack and the verdict. -/
  ready : CallReady p H C.idle K m0 (undoRoom c most) 1048576 i V R (verdictParts T.verdict ts) r m
  /-- The `Chainstate`. -/
  state : r 10 = K.state
  /-- The verdict. -/
  verdict : r 11 = T.verdict
  /-- The pool for the transactions of disconnected blocks. -/
  pool : r 12 = T.pool
  /-- It is a part of the node. -/
  stage : i.pool = true
  /-- The verdict is that of a valid block. -/
  reason : VerdictAt p H T.verdict 0#64 0#64 ts m
  /-- The active chain. -/
  active : V.active = xs ++ [d, e]
  /-- The node knows the entry before the tip. -/
  old : d ∈ K.known
  /-- It knows the tip. -/
  tip : e ∈ K.known
  /-- The tip comes after the other entry. -/
  link : K.tree.prev e = d
  /-- The program has more than one thread. -/
  threads : Given p 8 (13659328#64, 8) ∧ readLE m0 13659328#64 8 ≠ 0#64
  /-- The address of the table of the functions of a coin view. -/
  table : Given p 8 (13661360#64, 8) ∧ readLE m0 13661360#64 8 = 13519536#64
  /-- The queue of events. -/
  signals : T.signals ≠ 0#64

end BtcLean.Impl.ISA.RV64.Chain
