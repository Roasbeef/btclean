import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.RV64.Chain.MostWork.BlockTree
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCalls
import BtcLean.Impl.ISA.RV64.Chain.Tip.LogCalls
import BtcLean.Impl.ISA.RV64.Chain.Tip.LogWords
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipHost

/-!
  # The entry of `ConnectTip`

  The entry `e` comes after the tip `d` of the active chain. The set of coins fits the active chain,
  and the verdict of the caller is that of a valid block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The room that the function needs. It requests a block of 168 bytes and a larger block for the
list of `z` connected blocks, and it calls at most 40 functions. -/
def applyRoom (c z : Nat) : Nat := units 168 + units (48 * (z + 1)) + 40 * c

/-- The registers and the memory at the entry of `ConnectTip`. The active chain ends with the entry
`d`, and the program connects the block of the entry `e`. The code is in the memory `m0`. -/
structure ApplyEntry (p : Permissions) (lib : Library) (H : Heap (Data p)) (C : TipRest H)
    (B : List TipBlock → TipRest H) (K : ChainPlace) (T : TipPlace)
    (fits : List Word → Word → Prop) (lang cell : Word) (c : Nat) (m0 : Memory)
    (r : Nat → Word) (m : Memory) (k z : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y d e : Word) : Prop extends TipHost p lib H T cell m0 where
  /-- The code that returns the text of a string. -/
  text : Linked p CoreBlockRV64.image m0
  /-- The constants. -/
  words : LogWords p m0
  /-- The other functions. -/
  calls : ApplyCalls p lib H C B K T fits m0 c
  /-- The functions for the log. -/
  logs : LogCalls p lib H C K T lang m0 c
  /-- The node, the stack and the verdict. -/
  ready : CallReady p H C.idle K m0 (applyRoom c z) 1048576 ⟨k, true, z⟩ V R
    (verdictParts T.verdict ts) r m
  /-- The `Chainstate`. -/
  state : r 10 = K.state
  /-- The verdict. -/
  verdict : r 11 = T.verdict
  /-- The entry of the block. -/
  entry : r 12 = e
  /-- The list of connected blocks. -/
  trace : r 14 = T.trace
  /-- The pool for the transactions of disconnected blocks. -/
  pool : r 15 = T.pool
  /-- The verdict is that of a valid block. -/
  reason : VerdictAt p H T.verdict 0#64 0#64 ts m
  /-- The tip. -/
  last : V.active.getLast? = some d
  /-- The node knows the new entry. -/
  known : e ∈ K.known
  /-- It comes after the tip. -/
  link : K.tree.prev e = d
  /-- It has not failed, and the node has the block. -/
  sound : Sound V.status e
  /-- The active chain is not too long. -/
  small : V.active.length + 1 < 2 ^ 31
  /-- The node has not too many references to the block of the caller. -/
  few : k ≤ 2 ^ 30
  /-- The list of connected blocks is not too long. It may double its size. -/
  short : 48 * (z + 1) ≤ largeLimit
  /-- The program may read the pointers to the block. -/
  given : Shown p.readable 8 (r 13, 16)
  /-- They are in use. -/
  taken : H.Owned m (r 13) 16
  /-- They are apart from the stack, the verdict and the node. -/
  clear : ∀ s ∈ callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R),
    Apart s (r 13, 16)
  /-- The pointer to the block. -/
  first : readLE m (r 13) 8 = x
  /-- The pointer to the record that counts the references. -/
  second : readLE m (r 13 + 8#64) 8 = y
  /-- They are null pointers, or they lead to the block of the best candidate. -/
  block : x = 0#64 ∧ y = 0#64 ∨ x = T.block ∧ y = T.control ∧ y ≠ 0#64 ∧ e = T.most

end BtcLean.Impl.ISA.RV64.Chain
