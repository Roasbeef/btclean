import BtcLean.Impl.ISA.RV64.Chain.BtcdFastAdd

/-!
  # What btcd's checkConnectBlock gives to canFastAdd on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide Go BlockRules

/-- The locks of the block index and of the best header chain of the BlockChain at `b`. -/
def fastLocks (S : Given) (b : Word) : List (Word × Nat) :=
  [(S.data (b + 160#64) + 40#64, 4), (S.data (b + 176#64), 4)]

/-- The BlockChain at `b` has the index `T` and the best header chain `best` with the tip `t`. The
checkpoints are `points`. -/
structure FastSite (G : Program) (I : IndexView) (S : Given) (b : Word)
    (f : List (BitVec 8) → Word) (n : Nat) (T : Hash256 → List BlockHeader) (t : Word)
    (best : List BlockHeader) (points : List (Nat × Hash256)) : Prop where
  /-- The pointer to the index can be read. -/
  field : Shown G.p.readable 8 (b + 160#64, 8)
  /-- No function changes it. -/
  field' : Within S.I (b + 160#64, 8)
  /-- The pointer to the chain can be read. -/
  head : Shown G.p.readable 8 (b + 176#64, 8)
  /-- No function changes it. -/
  head' : Within S.I (b + 176#64, 8)
  /-- The index. -/
  index : IndexAt G I S (S.data (b + 160#64)) f n
  /-- The chains of its blocks. -/
  tree : TreeAt G S f T
  /-- The best header chain. -/
  view : ViewAt G S (S.data (b + 176#64)) t best
  /-- The checkpoints. -/
  checkpoints : CheckpointsAt G S b points
  /-- The lock of the index. -/
  lock : Owned G.p.readable G.p.writable 4 (S.data (b + 160#64) + 40#64, 4)
  /-- The lock of the chain. -/
  lock' : Owned G.p.readable G.p.writable 4 (S.data (b + 176#64), 4)
  /-- The locks are separate. -/
  apart : Away (S.data (b + 160#64) + 40#64, 4) [(S.data (b + 176#64), 4)]

end BtcLean.Impl.ISA.RV64.Chain
