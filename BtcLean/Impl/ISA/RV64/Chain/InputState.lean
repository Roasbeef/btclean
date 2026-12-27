import BtcLean.Impl.ISA.RV64.Chain.ConnectCode
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins

/-!
  # The state of btcd's CheckTransactionInputs on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `CheckTransactionInputs` writes besides the ids. -/
abbrev inputWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551280#64, 336), (x + 8#64, 32)]

/-- What it relies on. The view is at `v`. -/
abbrev inputHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551280#64, 336), (x + 8#64, 32), (v, 8)]

/-- The state of `CheckTransactionInputs`. -/
structure InputState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word) (txs : List Tx)
    (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : ConnectCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551280#64) depth (inputWrites x) (inputHolds x v) new k heap
  /-- The function owns the ids. -/
  pool : Pool G S A (x + 18446744073709551280#64) (inputHolds x v) hs heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n

end BtcLean.Impl.ISA.RV64.Chain
