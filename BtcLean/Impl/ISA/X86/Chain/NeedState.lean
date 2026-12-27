import BtcLean.Impl.ISA.X86.Chain.BtcdConnectEach
import BtcLean.Impl.ISA.X86.Chain.Go.BlockCoinCalls
import BtcLean.Impl.ISA.X86.Chain.Go.PlaceMap

/-!
  # The state of btcd's findInputsToFetch on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation BlockCoins CoinMapView Fresh Given Now PlaceView
  PlacesIn Pool)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- What `findInputsToFetch` writes besides the coins and the map of the positions. -/
abbrev needWrites (x : Word) : List (Word × Nat) :=
  [(x + 18446744073709551008#64, 184), (x + 18446744073709551520#64, 40),
    (x + 18446744073709551608#64, 8), (x + 8#64, 16)]

/-- What it relies on. The view is at `v`, and the block is at `b`. -/
abbrev needHolds (x v b : Word) : List (Word × Nat) :=
  [(x + 18446744073709551008#64, 184), (x + 18446744073709551520#64, 40),
    (x + 18446744073709551608#64, 8), (x + 8#64, 16), (x, 8), (v, 8), (b + 64#64, 4)]

/-- The state of `findInputsToFetch` in its loops. The map has the positions `g`. -/
structure NeedState (G : Program) (S : Given) (V : CoinMapView) (M : PlaceView) (A : Activation)
    (x v b : Word) (depth : Nat) (new : List (Word × Nat)) (k : Nat) (p : Word) (bs : List Word)
    (txs : List Tx) (hs₀ hs ms ks : List (Word × Nat)) (n : Nat) (t : CoinTable)
    (g : Hash256 → Option Nat) (c : Nat) (heap : Memory) : Prop where
  /-- The code. -/
  code : CoinCode G heap
  /-- The run goes on. -/
  now : Now G.base S A (x + 18446744073709551008#64) depth (needWrites x) (needHolds x v b) new k
    heap
  /-- The function owns the coins and the ids. -/
  pool : Pool G.base S A (x + 18446744073709551008#64) (needHolds x v b) hs heap
  /-- It owns the map of the positions. -/
  mine : Pool G.base S A (x + 18446744073709551008#64) (needHolds x v b) ms heap
  /-- It owns other ranges. -/
  other : Pool G.base S A (x + 18446744073709551008#64) (needHolds x v b) ks heap
  /-- These ranges are separate. -/
  far : ∀ s ∈ hs, Away s (ms ++ ks)
  /-- The map is, too. -/
  off : ∀ s ∈ ms, Away s ks
  /-- The coins and the ids. -/
  coins : BlockCoins G.base S V heap p bs txs hs t n
  /-- The map. -/
  map : ∃ f, M.holds heap (x + 18446744073709551560#64) ms f c ∧ PlacesIn f g
  /-- The coins are new or belong to the caller. -/
  fresh : ∀ s ∈ hs, Fresh G.base A.mem heap hs₀ s

end BtcLean.Impl.ISA.X86.Chain
