import BtcLean.Impl.ISA.RV64.Chain.CoinCode
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins

/-!
  # The state of btcd's fetchUtxosFromCache between two entries on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `fetchUtxosFromCache` writes besides the coins. -/
abbrev loadWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551536#64, 80), (x + 8#64, 40)]

/-- What it relies on. -/
abbrev loadHolds (x v : Word) : List (Word × Nat) :=
  [(x + 18446744073709551536#64, 80), (x + 8#64, 40), (v, 8)]

/-- The state between two entries. The ranges `ks` do not change. -/
structure LoadState (G : Program) (S : Given) (V : CoinMapView) (A : Activation) (x v : Word)
    (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (hs₀ hs ks : List (Word × Nat))
    (n : Nat) (t : CoinTable) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551536#64) depth (loadWrites x) (loadHolds x v) new k heap
  /-- The function owns the coins. -/
  pool : Pool G S A (x + 18446744073709551536#64) (loadHolds x v) hs heap
  /-- It owns other ranges. -/
  other : Pool G S A (x + 18446744073709551536#64) (loadHolds x v) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s ks
  /-- The coins. -/
  coins : CoinsIn G S V heap p hs t n
  /-- All ranges are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s
  /-- The other ranges have not changed. -/
  same : ∀ s ∈ ks, Same s A.mem heap

end BtcLean.Impl.ISA.RV64.Chain
