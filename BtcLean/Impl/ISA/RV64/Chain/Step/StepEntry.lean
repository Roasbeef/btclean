import BtcLean.Impl.ISA.RV64.Chain.Objects.Given
import BtcLean.Impl.ISA.RV64.Chain.Step.StepCalls
import BtcLean.Impl.ISA.RV64.Chain.Step.StepRanges
import BtcLean.Impl.ISA.RV64.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.RV64.Chain.Tips.TipCover

/-!
  # The call of a step of Core's chain activation on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The registers and the memory at the entry of `ActivateBestChainStep`. The node has the state
`V`. The texts of the verdict have the blocks `ts`. The caller passes the address of the pointers
`x` and `y` to the block of the best candidate and its record, or of two null pointers. -/
structure StepEntry (p : Permissions) (lib : Library) (H : Heap (Data p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (cell : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y : Word) : Prop where
  /-- The host. -/
  host : Host p lib cell m
  /-- The code of the chain selection. -/
  code : ChainCode p m
  /-- The code of the function. -/
  act : Linked p CoreActiveRV64.image m
  /-- The code that returns the text of a string. -/
  text : Linked p CoreBlockRV64.image m
  /-- The allocator and the tree functions. -/
  cover : TipCover p lib H
  /-- The other functions. -/
  calls : StepCalls p lib H W K A fits m c
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (stepWhole r)
  /-- The `Chainstate`. -/
  state : r 10 = K.state
  /-- The verdict. -/
  verdict : r 11 = A.verdict
  /-- The best candidate. -/
  most : r 12 = A.most
  /-- The list of new blocks for other parts of the program. -/
  trace : r 15 = A.trace
  /-- The place of the pool for the transactions of disconnected blocks. -/
  pool : A.pool = r 2 - 304#64
  /-- The node. -/
  node : FullNode p H W K ⟨k, false, 0⟩ V R (stepWhole r) m
  /-- The program has not taken many references to the block of the caller. -/
  few : k < 2 ^ 30
  /-- The verdict is that of a valid block. -/
  reason : VerdictAt p H A.verdict 0#64 0#64 ts m
  /-- The program may read the pointers to the block. -/
  given : Shown p.readable 8 (r 13, 16)
  /-- The pointers. -/
  pair : readLE m (r 13) 8 = x ∧ readLE m (r 13 + 8#64) 8 = y
  /-- They are null pointers, or they lead to the block of the best candidate. -/
  block : x = 0#64 ∧ y = 0#64 ∨ x = A.block ∧ y = A.control ∧ y ≠ 0#64
  /-- The program may write the flag for a failed block. -/
  found : Owned p.readable p.writable 1 (r 14, 1)
  /-- The verdict is in use, and it is apart from the stack and the node. -/
  extra : ∀ q ∈ verdictParts A.verdict ts,
    H.Owned m q.1 q.2 ∧ ∀ s ∈ stepWhole r :: nodeParts K V R, Apart s q
  /-- So are the pointers and the flag. -/
  own : ∀ q ∈ [(r 13, 16), (r 14, 1)], H.Owned m q.1 q.2 ∧
    ∀ s ∈ stepWhole r :: (verdictParts A.verdict ts ++ nodeParts K V R), Apart s q
  /-- They do not overlap. -/
  off : Apart (r 13, 16) (r 14, 1)
  /-- The constant 1.0. -/
  one : Given p 4 (9401280#64, 4) ∧ readLE m 9401280#64 4 = 1065353216#64
  /-- The program has more than one thread. -/
  threads : Given p 8 (13659328#64, 8) ∧ readLE m 13659328#64 8 ≠ 0#64

end BtcLean.Impl.ISA.RV64.Chain
