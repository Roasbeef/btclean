import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.RV64.Chain.VoteSite
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.WindowAt
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.ForkAt

/-!
  # A call of `thresholdState` on x86-64

  `deploymentState` asks `thresholdState` for the state of a soft fork behind a node.

  Checked claims: none. This module describes the arguments of the call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CheckerAt Given IndexView WindowAt)
open BtcLean.Impl.ISA.RV64.Chain (VoteSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

/-- The chain `l` ends at the node in RBX. The interface value in RCX and RDI asks for the
fork `F` on the chain at `b`. The word at RSI points to the map with the known states. -/
structure ThresholdCall (G : Program) (S : Given) (V : IndexView)
    (T : Hash256 → List BlockHeader) (f : List (BitVec 8) → Word) (n : Nat) (F : SoftFork)
    (d b i p : Word) (period threshold : Nat) (l : List BlockHeader) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The index of the chain. -/
  site : VoteSite G.base S V T b i f n
  /-- The parameters of the fork. -/
  fork : ForkAt G S d b F
  /-- The parameters of the network. -/
  window : WindowAt G.base S b period threshold
  /-- A period has more than one block. -/
  two : 2 ≤ period
  /-- There is a limit for the number of periods. -/
  few : l.length / period < 2 ^ 24
  /-- The blocks. -/
  chain : ChainAt G.base S (r 3) l
  /-- The index knows them. -/
  known : ∀ s x t, l = s ++ x :: t → T x.hash = x :: t
  /-- The methods of the question. -/
  table : r 1 = btcdAMD64CheckerTableBase
  /-- Its object. -/
  ask : CheckerAt G.base m (r 7) d b
  /-- The cell with the map can be read. -/
  shown : Shown (reads G.p) 8 (r 6, 8)
  /-- No function changes it. -/
  own : Within S.I (r 6, 8)
  /-- The map. -/
  map : readLE S.start (r 6) 8 = p
  /-- Nobody has the lock of the index. -/
  free : readLE m (i + 40#64) 4 = 0#64

end BtcLean.Impl.ISA.X86.Chain
