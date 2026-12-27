import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FrameHeld

/-!
# The frame of `GetCoin` of a cache

Checked claims: none, this module has the description only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The frame of `GetCoin` has 112 bytes and eleven registers. -/
abbrev giveSaves : List (Nat × Nat) :=
  [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19), (48, 20), (56, 21), (64, 22), (72, 23), (80, 24),
    (88, 25)]

/-- The registers that the function does not use. -/
abbrev giveSame : List Nat := [3, 4, 26, 27]

/-- The registers and the frame of `GetCoin`. -/
structure GiveFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  held : FrameHeld p lib H cell 112 104 giveSaves giveSame r u heap
  /-- The object of the caller. -/
  u18 : u 18 = r 12
  /-- The guard. -/
  u23 : u 23 = cell

end BtcLean.Impl.ISA.RV64.Chain
