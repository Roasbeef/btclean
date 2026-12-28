import BtcLean.Impl.ISA.BlockRules.CoinSigOps
import BtcLean.Impl.ISA.X86.Chain.CoinRuntime
import BtcLean.Impl.ISA.X86.Chain.ConnectCode
import BtcLean.Impl.ISA.X86.Chain.CostKept
import BtcLean.Impl.ISA.X86.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict

/-!
  # The state of btcd's functions for the cost of the signature checks

  The functions `CountP2SHSigOps` and `GetSigOpCost` have frames of the same size. Both go over
  the inputs and look up each coin in the view. They return an error if a coin is missing.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The ranges that the function writes. The stack pointer of the caller is `x`, and `w` bytes are
for the arguments. -/
def costWrites (x : Word) (w : Nat) : List (Word × Nat) :=
  [(x + 18446744073709551368#64, 248), (x + 8#64, w)]

/-- The ranges that a call leaves alone. The view is at `v`. -/
def costHolds (x v : Word) (w : Nat) : List (Word × Nat) :=
  [(x + 18446744073709551368#64, 248), (x + 8#64, w), (x, 8), (v, 8)]

/-- The state of one of the functions. -/
structure CostState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (w depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551368#64) depth (costWrites x w) (costHolds x v w) new k
    heap
  /-- The function owns the ids. -/
  pool : Pool G.base S A (x + 18446744073709551368#64) (costHolds x v w) hs heap
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n

/-- The result if the view lacks a coin: the function returns a RuleError. The ids may be new. -/
def CostError (G : Program) (S : Given) (V : CoinMapView) (start : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat)
    (q : Nat → Word) (last : Memory) : Prop :=
  q 3 = ruleErrorTable ∧ ∃ hs', BlockCoins G.base S V last p bs txs hs' t n ∧
    ∀ s ∈ hs', Fresh G.base start last hs s

end BtcLean.Impl.ISA.X86.Chain
