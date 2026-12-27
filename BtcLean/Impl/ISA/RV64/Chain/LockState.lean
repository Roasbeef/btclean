import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.RV64.Chain.SequenceCode

/-!
  # The state of btcd's calcSequenceLock on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `calcSequenceLock` writes besides the maps. The lock is at `a`. -/
abbrev lockWrites (x a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551392#64, 224), (x + 8#64, 40)]

/-- What it relies on. The view is at `v`. -/
abbrev lockHolds (x v a : Word) : List (Word × Nat) :=
  [(a, 16), (x + 18446744073709551392#64, 224), (x + 8#64, 40), (v, 8)]

/-- The state of `calcSequenceLock`. -/
structure LockState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v a : Word)
    (depth k : Nat) (p : Word) (bs : List Word) (txs : List Tx) (hs ks : List (Word × Nat))
    (t : CoinTable) (n : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : SequenceCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551392#64) depth (lockWrites x a) (lockHolds x v a) [(a, 16)]
    k heap
  /-- The function owns the coins and other ranges. -/
  pool : Pool G S A (x + 18446744073709551392#64) (lockHolds x v a) (hs ++ ks) heap
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n

end BtcLean.Impl.ISA.RV64.Chain
