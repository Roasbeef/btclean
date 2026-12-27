import BtcLean.Impl.ISA.RV64.Chain.BlocksAt
import BtcLean.Impl.ISA.RV64.Chain.BtcdJoinWhole
import BtcLean.Impl.ISA.RV64.Chain.ContextGiven
import BtcLean.Impl.ISA.RV64.Chain.Orphan

/-!
  # What holds while btcd accepts the blocks that wait in the orphan pool

  The function accepts one waiting block after the other. So the conditions for one block have to
  hold in each state between them.

  Checked claims: none. This module has these conditions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow
open Wide Go

/-- The block is in the database, or it waits in the pool. -/
def Among (stored : Hash256 → Option BtcLean.Block) (os : List Orphan) (B : BtcLean.Block) : Prop :=
  (∃ K, stored K = some B) ∨ ∃ o ∈ os, o.block = B

/-- The function starts with the database `stored`, a cache of `count` coins, an index of `k`
nodes and the waiting blocks `os`. Each block costs at most `most`, and it adds at most `step`
coins to the cache. -/
structure OrphanBounds (G : Program) (V : IndexView) (C : CoinView) (S : Given)
    (b i v : Word) (stored : Hash256 → Option BtcLean.Block) (count k : Nat) (os : List Orphan)
    (most step : Nat) : Prop where
  /-- maybeAcceptBlock can check each block behind each chain that the node can have then. -/
  context : ∀ (S' : Given) (m : Memory) (s : BestStore) (t : Word) (c : CoinState)
    (W : Word → Word) (f : List (BitVec 8) → Word) (T : Hash256 → List BlockHeader)
    (ms : List (Word × Nat)) (j : Nat), Extends S S' →
    BlocksAt G V C S' m b i v s t c W f T ms j →
    (∀ K B, c.stored K = some B → Among stored os B) → ∀ p bs,
    KnownAt G C S' s.status c.stored (f (hashKey (firstHash C))) p bs →
    ContextGiven G C S' b p (C.after bs).headers 0#64 0#64 (fun _ _ => true) (· = .none) ∧
      bs.length + 1 < 2 ^ 27
  /-- The cost of one block and the number of coins that it adds. -/
  joins : ∀ o ∈ os, ∀ n ≤ count + os.length * step, ∀ j ≤ k + os.length,
    ∀ bs cs : List BtcLean.Block, (∀ B ∈ bs, Among stored os B) → (∀ B ∈ cs, Among stored os B) →
    bs.length < 2 ^ 27 → cs.length < 2 ^ 27 →
    (∀ i ≤ n + 2 * o.block.size, joinCost G V C o.block n j 0 bs cs i ≤ most) ∧
      chosenCount C (2 * o.block.size) (o.block :: bs) cs + o.block.size ≤ step

end BtcLean.Impl.ISA.RV64.Chain
