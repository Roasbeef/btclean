import BtcLean.Impl.ISA.RV64.Chain.PeriodSite
import BtcLean.Impl.ISA.RV64.Chain.StepLibs
import BtcLean.Impl.ISA.RV64.Chain.VoteSite
import BtcLean.Impl.ISA.RV64.Chain.Go.CheckerAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ForkAt
import BtcLean.Impl.ISA.RV64.Chain.Go.StateLibrary
import BtcLean.Impl.ISA.RV64.Chain.Go.WindowAt

/-!
  # A call of btcd's thresholdState

  The function gets the chain object, the last block, the questions about the fork as an
  interface value and a pointer to the map with the known states.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Go BlockRules

/-- The map at `p` has the ranges `ms` and right states for the blocks with the keys of `c`. -/
structure StatesAt (G : Program) (W : StateView) (T : Hash256 → List BlockHeader) (F : SoftFork)
    (period threshold : Nat) (m : Memory) (p : Word) (ms : List (Word × Nat))
    (c : Finmap fun _ : List (BitVec 8) => Nat) : Prop where
  /-- The map. -/
  map : W.holds m p ms c
  /-- Each entry is for a block of the index. The number is the state behind this block. -/
  valid : ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ T H ≠ [] ∧
    s = stateCode (deploymentState (F.checker period threshold) F.speedy (T H))

/-- The chain `l` ends at the node in X11. The interface value in X12 and X13 asks for the fork
`F` on the chain at `b`. The word at X14 points to the map with the states `c`. -/
structure PeriodCall (G : Program) (S : Given) (V : IndexView) (T : Hash256 → List BlockHeader)
    (f : List (BitVec 8) → Word) (n : Nat) (F : SoftFork) (d b i p : Word)
    (period threshold : Nat) (l : List BlockHeader) (r : Nat → Word) (m : Memory) : Prop where
  /-- The index of the chain. -/
  site : VoteSite G S V T b i f n
  /-- The parameters of the fork. -/
  fork : ForkAt G S d b F
  /-- The parameters of the network. -/
  window : WindowAt G S b period threshold
  /-- A period has more than one block. -/
  two : 2 ≤ period
  /-- There is a limit for the number of periods. -/
  few : l.length / period < 2 ^ 24
  /-- The blocks. -/
  chain : ChainAt G S (r 11) l
  /-- The index knows them. -/
  known : ∀ s x t, l = s ++ x :: t → T x.hash = x :: t
  /-- The methods of the question. -/
  table : r 12 = BlockImages.btcdRV64CheckerTableBase
  /-- Its object. -/
  ask : CheckerAt G m (r 13) d b
  /-- The cell with the map can be read. -/
  shown : Shown G.p.readable 8 (r 14, 8)
  /-- No function changes it. -/
  own : Within S.I (r 14, 8)
  /-- The map. -/
  map : readLE S.start (r 14) 8 = p
  /-- Nobody has the lock of the index. -/
  free : readLE m (i + 40#64) 4 = 0#64

/-- The places of the call. The loops start at the last block of the last full period. -/
def periodSite (S : Given) (T : Hash256 → List BlockHeader) (f : List (BitVec 8) → Word) (n : Nat)
    (F : SoftFork) (d b i p : Word) (period threshold : Nat) (l : List BlockHeader)
    (old : List (Word × Nat)) (cost : Nat) (r : Nat → Word) : PeriodSite where
  b := b
  i := i
  d := d
  p := p
  F := F
  period := period
  threshold := threshold
  T := T
  f := f
  n := n
  a := back S (r 11) (l.length % period)
  chain := l.drop (l.length % period)
  count := l.length / period
  cost := cost
  old := old

/-- The function takes at most this much from the heap for `count` periods and a map with
`card` states. -/
def periodCost (G : Program) (W : StateView) (count card : Nat) : Nat :=
  4 * G.fee + (count * (16 * G.fee + 176 + 32 * count) + W.total card +
    count * (36 * G.fee + 352 + W.total (card + count)))

end BtcLean.Impl.ISA.RV64.Chain
