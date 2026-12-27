import BtcLean.Impl.ISA.RV64.Chain.CoinCode
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins
import BtcLean.Impl.ISA.RV64.Chain.Go.PlaceMap

/-!
  # The state of btcd's findInputsToFetch on RV64

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `findInputsToFetch` writes besides the coins and the map of the positions. -/
abbrev needWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551008#64, 192), (x + 18446744073709551528#64, 40), (x + 8#64, 16)]

/-- What it relies on. The view is at `v`, and the block is at `b`. -/
abbrev needHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551008#64, 192), (x + 18446744073709551528#64, 40), (x + 8#64, 16),
    (v, 8), (b + 64#64, 4)]

/-- The state of `findInputsToFetch` in its loops. The map has the positions `g`. -/
structure NeedState (G : Program) (S : Given) (V : CoinMapView) (M : PlaceView) (A : Activation)
    (x v b : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs ms ks : List (Word × Nat)) (n : Nat) (t : CoinTable)
    (g : Hash256 → Option Nat) (c : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G.p heap
  /-- The run goes on. -/
  now : Now G S A (x + 18446744073709551008#64) depth (needWrites x) (needHolds x v b) new k heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G S A (x + 18446744073709551008#64) (needHolds x v b) hs heap
  /-- It owns the map of the positions. -/
  mine : Pool G S A (x + 18446744073709551008#64) (needHolds x v b) ms heap
  /-- It owns other ranges. -/
  other : Pool G S A (x + 18446744073709551008#64) (needHolds x v b) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s (ms ++ ks)
  /-- The map is, too. -/
  off : ∀ s ∈ ms, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G S V heap p bs txs hs t n
  /-- The map. -/
  map : ∃ f, M.holds heap (x + 18446744073709551568#64) ms f c ∧ PlacesIn f g
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G A.mem heap hs₀ s

end BtcLean.Impl.ISA.RV64.Chain
