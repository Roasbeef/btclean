import BtcLean.Impl.ISA.BlockRules.CoinSigOps
import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolMeet
import BtcLean.Impl.ISA.RV64.Chain.CoinRuntime

/-!
  # The state of btcd's functions for the cost of the signature checks

  The functions `CountP2SHSigOps` and `GetSigOpCost` have frames of the same size. Both go over
  the inputs and look up each coin in the view. They return an error if a coin is missing.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- The ranges that the function writes. The stack pointer of the caller is `x`, and `w` bytes are
for the arguments. -/
def costWrites (x : Word) (w : Nat) : List (Word × Nat) :=
  [(x + 18446744073709551376#64, 240), (x + 8#64, w)]

/-- The ranges that a call leaves alone. The view is at `v`. -/
def costHolds (x v : Word) (w : Nat) : List (Word × Nat) :=
  [(x + 18446744073709551376#64, 240), (x + 8#64, w), (v, 8)]

/-- The state of one of the functions. -/
structure CostState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (w depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551376#64) depth (costWrites x w) (costHolds x v w) new k heap
  /-- The function owns the ids. -/
  pool : Pool G S A (x + 18446744073709551376#64) (costHolds x v w) hs heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n

/-- What the function keeps on its stack. -/
structure CostKept (u : Nat → Word) (p : Word) (m : Memory) : Prop where
  /-- The return address. -/
  back : readLE m (u 2 + 18446744073709551376#64) 8 = u 1
  /-- The transaction. -/
  tx : readLE m (u 2 + 8#64) 8 = u 10
  /-- The view. -/
  view : readLE m (u 2 + 24#64) 8 = u 12
  /-- The map of the view. -/
  map : readLE m (u 12) 8 = p

/-- The result if the view lacks a coin: the function returns a RuleError. The ids may be new. -/
def CostError (G : Program) (S : Given) (V : CoinMapView) (start : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat)
    (q : Nat → Word) (last : Memory) : Prop :=
  q 11 = ruleErrorTable ∧ ∃ hs', BlockCoins G S V last p bs txs hs' t n ∧
    ∀ s ∈ hs', Fresh G start last hs s

end BtcLean.Impl.ISA.RV64.Chain
