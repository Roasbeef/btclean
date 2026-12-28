import BtcLean.Impl.ISA.BlockImages.BtcdDeploymentAMD64
import BtcLean.Impl.ISA.RV64.Chain.VoteSite
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.WindowAt
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.X86.Chain.Go.ForkAt

/-!
  # A call of `thresholdStateTransition` on x86-64

  `thresholdState` asks `thresholdStateTransition` for the state behind the last block of a
  period.

  Checked claims: none. This module describes the arguments of the call.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CheckerAt Given IndexView WindowAt)
open BtcLean.Impl.ISA.RV64.Chain (VoteSite)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus Wide Go BlockRules

/-- The chain `h :: y :: older` ends at the node in RBX. The interface value in RCX and RDI
asks for the fork `F` on the chain at `b`. The low half of RSI has the length of a period. -/
structure StepCall (G : Program) (S : Given) (V : IndexView) (T : Hash256 → List BlockHeader)
    (f : List (BitVec 8) → Word) (n : Nat) (F : SoftFork) (d b i : Word) (period threshold : Nat)
    (h y : BlockHeader) (older : List BlockHeader) (r : Nat → Word) (m : Memory) : Prop where
  /-- The index of the chain. -/
  site : VoteSite G.base S V T b i f n
  /-- The parameters of the fork. -/
  fork : ForkAt G S d b F
  /-- The parameters of the network. -/
  window : WindowAt G.base S b period threshold
  /-- The blocks. -/
  chain : ChainAt G.base S (r 3) (h :: y :: older)
  /-- The index knows the parent. -/
  known : T y.hash = y :: older
  /-- The heights are small. -/
  low : older.length + 2 < 2 ^ 31
  /-- The blocks fill at least one period. -/
  long : period ≤ older.length + 2
  /-- The methods of the question. -/
  table : r 1 = btcdAMD64CheckerTableBase
  /-- Its object. -/
  ask : CheckerAt G.base m (r 7) d b
  /-- The length of a period. -/
  blocks : (r 6).setWidth 32 = BitVec.ofNat 32 period
  /-- Nobody has the lock of the index. -/
  free : readLE m (i + 40#64) 4 = 0#64

end BtcLean.Impl.ISA.X86.Chain
