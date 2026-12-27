import BtcLean.Impl.ISA.RV64.Chain.Connect.RunCells
import BtcLean.Impl.ISA.RV64.Chain.Connect.RunFault

/-!
# The loop of `ConnectBlock` that reads the heights of the spent coins

Checked claims: none, this module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)

variable {p : Permissions} {H : Heap (Data p)}

/-- The heights of the coins. -/
abbrev heightsOf (spends : List Coin) : List Nat := spends.map (·.provenance.height)

/-- The function has stored the heights of the first `j` coins. The inputs start at `b`. -/
structure CellLoop (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (C : ConnectContext) (K : ScriptCaches p H) (F : List (Word × Nat)) (m : Memory) (a : Word)
    (i cost fees : Nat) (coins : UtxoSet) (spent : Nat) (o : RunOwn) (spends : List Coin) (j : Nat)
    (u : Nat → Word) (heap : Memory) : Prop where
  /-- The index of the input. -/
  u18 : u 18 = BitVec.ofNat 64 j
  /-- The state object of the transaction. -/
  state : EmptyState p H (txState r) heap
  /-- The cells. -/
  cells : CellsHold o.heights (heightsOf spends) j heap
  /-- The rest of the state. -/
  now : ∃ F', RunState V lib cell r C K F m a i cost fees coins (spent + j * V.cost) F' o
    spends.length u heap

end BtcLean.Impl.ISA.RV64.Chain
