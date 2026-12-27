import BtcLean.Impl.ISA.RV64.Chain.Go.CoinMapRules
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.Symbolic.Spares

/-!
  # The maps of a map slice

  Checked claims: none, this file has only definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- One map of a slice: its header, its ranges and its contents. -/
abbrev SliceMapData := Word × List (Word × Nat) × (List (BitVec 8) → Option Word)

/-- The map slice at `p` has the maps `maps` in the array at `a`. -/
structure SliceBody (P : Permissions) (V : CoinMapView) (m : Memory) (p : Word)
    (ms : List (Word × Nat)) (n : Nat) (a : Word) (maps : List SliceMapData) : Prop where
  /-- The lock is a range of the map slice. -/
  lock : (p, 8) ∈ ms
  /-- It can be read and written. -/
  owned : Owned P.readable P.writable 8 (p, 8)
  /-- The slice of maps is a range of the map slice. -/
  head : (p + 8#64, 24) ∈ ms
  /-- It can be read. -/
  seen : Shown P.readable 8 (p + 8#64, 24)
  /-- It does not meet the lock. -/
  past : Apart (p, 8) (p + 8#64, 24)
  /-- The address of the maps. -/
  array : readLE m (p + 8#64) 8 = a
  /-- The number of the maps. -/
  count : readLE m (p + 16#64) 8 = BitVec.ofNat 64 maps.length
  /-- There are few maps. -/
  few : maps.length < 2 ^ 31
  /-- The array is a range of the map slice. -/
  cells : (a, 8 * maps.length) ∈ ms
  /-- It can be read. -/
  shown : Shown P.readable 8 (a, 8 * maps.length)
  /-- It does not meet the lock. -/
  off : Apart (p, 8) (a, 8 * maps.length)
  /-- The addresses of the headers of the maps. -/
  links : ∀ i (h : i < maps.length), readLE m (a + BitVec.ofNat 64 (8 * i)) 8 = maps[i].1
  /-- Each map is one of the runtime. -/
  each : ∀ x ∈ maps, V.holds m x.1 x.2.1 x.2.2 n
  /-- Its ranges are ranges of the map slice. -/
  among : ∀ x ∈ maps, ∀ s ∈ x.2.1, s ∈ ms
  /-- They do not meet the lock. -/
  clear : ∀ x ∈ maps, ∀ s ∈ x.2.1, Apart (p, 8) s
  /-- They do not meet the slice of maps or its array. -/
  beside : ∀ x ∈ maps, ∀ s ∈ x.2.1,
    Apart s (p + 8#64, 24) ∧ Apart s (a, 8 * maps.length)
  /-- The ranges of two maps do not meet. -/
  separate : maps.Pairwise fun x y => ∀ s ∈ x.2.1, ∀ t ∈ y.2.1, Apart s t

end BtcLean.Impl.ISA.RV64.Go
