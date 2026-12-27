import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.X86.Chain.Step.StepCalls
import BtcLean.Impl.ISA.X86.Chain.Step.StepRanges
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.X86.Chain.Tips.TipCover

/-!
  # The call of a step of Core's chain activation on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The registers and the memory at the entry of `ActivateBestChainStep`. The node has the state
`V`. The texts of the verdict have the blocks `ts`. The caller passes the address of the pointers
`x` and `y` to the block of the best candidate and its record, or of two null pointers. -/
structure StepEntry (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word) (c : Nat)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y : Word) : Prop where
  /-- The host. -/
  host : Host p lib fs
  /-- The code of the chain selection. -/
  code : ChainCode p m
  /-- The code of the function. -/
  act : Linked p CoreActiveAMD64.image m
  /-- The code that returns the text of a string. -/
  text : Linked p CoreBlockAMD64.image m
  /-- The allocator and the tree functions. -/
  cover : TipCover p lib H
  /-- The other functions. -/
  calls : StepCalls p lib H W K A fits fs m c
  /-- The return address. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The function may read it. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The direction flag is clear. -/
  forward : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 1048968#64, 1048968)
  /-- The `Chainstate`. -/
  state : r 7 = K.state
  /-- The verdict. -/
  verdict : r 6 = A.verdict
  /-- The best candidate. -/
  most : r 2 = A.most
  /-- The list of new blocks for other parts of the program. -/
  trace : r 9 = A.trace
  /-- The place of the pool for the transactions of disconnected blocks. -/
  pool : A.pool = r 4 - 248#64
  /-- The node. -/
  node : FullNode (user p) H W K ⟨k, false, 0⟩ V R (stepWhole r) m
  /-- The node has few references to the block of the caller. -/
  few : k < 2 ^ 30
  /-- The verdict is that of a valid block. -/
  reason : VerdictAt (user p) H A.verdict 0#64 0#64 ts m
  /-- The program may read the pointers to the block. -/
  given : Shown (reads p) 8 (r 1, 16)
  /-- The pointers. -/
  pair : readLE m (r 1) 8 = x ∧ readLE m (r 1 + 8#64) 8 = y
  /-- They are null pointers, or they lead to the block of the best candidate. -/
  block : x = 0#64 ∧ y = 0#64 ∨ x = A.block ∧ y = A.control ∧ y ≠ 0#64
  /-- The program may write the flag for a failed block. -/
  found : Owned (reads p) (writes p) 1 (r 8, 1)
  /-- The verdict is in use, and it is apart from the stack and the node. -/
  extra : ∀ q ∈ verdictParts A.verdict ts,
    H.Owned m q.1 q.2 ∧ ∀ s ∈ stepWhole r :: nodeParts K V R, Apart s q
  /-- So are the pointers and the flag. -/
  own : ∀ q ∈ [(r 1, 16), (r 8, 1)], H.Owned m q.1 q.2 ∧
    ∀ s ∈ stepWhole r :: (verdictParts A.verdict ts ++ nodeParts K V R), Apart s q
  /-- They do not overlap. -/
  off : Apart (r 1, 16) (r 8, 1)
  /-- The constants of an empty pool: no memory in use, and a limit of 20 million bytes. -/
  limits : (Shown (reads p) 16 (12680016#64, 16) ∧ Fixed (writes p) (12680016#64, 16)) ∧
    readLE m 12680016#64 8 = 0#64 ∧ readLE m 12680024#64 8 = 20000000#64
  /-- The program has more than one thread. -/
  threads : (Shown (reads p) 8 (16514432#64, 8) ∧ Fixed (writes p) (16514432#64, 8)) ∧
    readLE m 16514432#64 8 ≠ 0#64

end BtcLean.Impl.ISA.X86.Chain
