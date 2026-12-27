import BtcLean.Impl.ISA.RV64.Chain.BtcdVoteAsk

/-!
  # A call of btcd's thresholdStateTransition

  The function gets the old state, the last block of a period, the questions about the fork
  as an interface value and the length of a period.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go BlockRules

/-- The chain `h :: y :: l` ends at the node in X11, and its blocks fill `k + 1` periods. The
interface value in X12 and X13 asks for the fork `F` on the chain at `b`. -/
structure StepCall (G : Program) (S : Given) (V : IndexView) (T : Hash256 → List BlockHeader)
    (f : List (BitVec 8) → Word) (n : Nat) (F : SoftFork) (d b i : Word) (period threshold : Nat)
    (h y : BlockHeader) (l : List BlockHeader) (r : Nat → Word) (m : Memory) : Prop where
  /-- The index of the chain. -/
  site : VoteSite G S V T b i f n
  /-- The parameters of the fork. -/
  fork : ForkAt G S d b F
  /-- The parameters of the network. -/
  window : WindowAt G S b period threshold
  /-- The blocks. -/
  chain : ChainAt G S (r 11) (h :: y :: l)
  /-- The index knows the parent. -/
  known : T y.hash = y :: l
  /-- The heights are small. -/
  low : l.length + 2 < 2 ^ 31
  /-- The blocks fill at least one period. -/
  long : period ≤ l.length + 2
  /-- The methods. -/
  table : r 12 = BlockImages.btcdRV64CheckerTableBase
  /-- The object. -/
  ask : CheckerAt G m (r 13) d b
  /-- The length of a period. -/
  blocks : r 14 = BitVec.ofNat 64 period
  /-- Nobody has the lock of the index. -/
  free : readLE m (i + 40#64) 4 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
