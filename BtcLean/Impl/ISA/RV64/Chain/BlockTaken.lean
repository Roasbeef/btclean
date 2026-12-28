import BtcLean.Impl.ISA.RV64.Chain.WholeCost
import BtcLean.Impl.ISA.RV64.Chain.BlockSettled
import BtcLean.Impl.ISA.RV64.Chain.BlocksAt

/-!
  # A new block in btcd's block index

  This is the result of maybeAcceptBlock for a block that passes the checks. The database has the
  block, its header has a node, and the best chain is the first choice again.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function started in the memory `m` with the coins `c` and the headers `T`. Its storage was
in the ranges `old`. It returns with the memory `heap`. The block `B` comes behind the blocks
`bs`. The function has made the objects `N`, which never change again. -/
structure BlockTaken (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (b i v x : Word) (c : CoinState) (k : Nat)
    (T : Hash256 → List BlockHeader) (B : BtcLean.Block) (bs : List BtcLean.Block)
    (N : List (Word × Nat)) (s' : BestStore) (t' : Word) (c' : CoinState) (W' : Word → Word)
    (f' : List (BitVec 8) → Word)
    (T' : Hash256 → List BlockHeader) (ms' : List (Word × Nat)) (k' : Nat) (q : Nat → Word)
    (heap : Memory) : Prop where
  /-- The objects are new. -/
  news : ∀ r ∈ N, Fresh G m heap [] r
  /-- The storage does not meet them. -/
  away : ∀ r ∈ ms' ++ s'.ranges, Away r N
  /-- The storage is the old storage or new. -/
  fresh : ∀ r ∈ ms' ++ s'.ranges, Fresh G m heap old r
  /-- The inputs are the same. -/
  inputs : Extends S (S.keep heap N)
  /-- The state. -/
  state : BlocksAt G V C (S.keep heap N) heap b i v s' t' c' W' f' T' ms' k'
  /-- The block passes the checks. -/
  passes : BlockPasses C.pow C.params (C.after bs) B
  /-- The database has the block. -/
  stored : c'.stored = Function.update c.stored B.header.hash (some B)
  /-- The headers of its chain. -/
  head : T' B.header.hash = (C.after (B :: bs)).headers
  /-- The other headers are the same. -/
  heads : ∀ K ≠ B.header.hash, T' K = T K
  /-- The loaded blocks stay. -/
  blocks : ∀ y B' n, c.blocks y B' n → c'.blocks y B' n
  /-- The block is loaded. -/
  block : c'.blocks x B (bs.length + 1)
  /-- The best chain stays the same, or the new block is its last one. -/
  chain : c'.chain = c.chain ∨ c'.chain = B :: bs
  /-- The function returns an error only if it refuses a block of the new chain. -/
  answer : q 11 = 0#64 ∨ q 11 = ruleErrorTable ∧ Refuted C (B :: bs)
  /-- The function has loaded at most this many blocks and coins. -/
  count : c'.count ≤ chosenCount C (c.count + 2 * B.size) (B :: bs) c.chain + B.size
  /-- The index has at most one more node. -/
  nodes : k' ≤ k + 1
  /-- No node is left to save. -/
  clean : s'.dirty = ∅

end BtcLean.Impl.ISA.RV64.Chain
