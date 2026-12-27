import BtcLean.Impl.ISA.RV64.Chain.Tip.UndoEntry
import BtcLean.Impl.ISA.X86.Chain.Tip.TipHost
import BtcLean.Impl.ISA.X86.Chain.Tip.UndoCalls

/-!
  # The entry of `DisconnectTip` on x86-64

  Checked claims:
  * `UndoEntry` states the assumptions at the entry. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The registers and the memory at the entry of `DisconnectTip`. The active chain ends with the
entries `d` and `e`. The code is in the memory `m0`. -/
structure UndoEntry (p : Permissions) (lib : Library) (H : Heap (UserData p)) (C : TipRest H)
    (K : ChainPlace) (T : TipPlace) (fs : Word) (c most : Nat) (m0 : Memory) (r : Nat → Word)
    (m : Memory) (i : Stage) (V : ChainView) (R ts : List (Word × Nat)) (xs : List Word)
    (d e : Word) : Prop extends TipHost p lib H T fs m0 where
  /-- The other functions. -/
  calls : UndoCalls p lib H C K T fs m0 c most
  /-- The node, the stack and the verdict. -/
  ready : CallReady p H C.idle K m0 (undoRoom c most) 1048576 i V R (verdictParts T.verdict ts) r m
  /-- The `Chainstate`. -/
  state : r 7 = K.state
  /-- The verdict. -/
  verdict : r 6 = T.verdict
  /-- The pool for the transactions of disconnected blocks. -/
  pool : r 2 = T.pool
  /-- It is a part of the node. -/
  stage : i.pool = true
  /-- The verdict is that of a valid block. -/
  reason : VerdictAt (user p) H T.verdict 0#64 0#64 ts m
  /-- The active chain. -/
  active : V.active = xs ++ [d, e]
  /-- The node knows the entry before the tip. -/
  old : d ∈ K.known
  /-- It knows the tip. -/
  tip : e ∈ K.known
  /-- The tip comes after the other entry. -/
  link : K.tree.prev e = d

end BtcLean.Impl.ISA.X86.Chain
