import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash.Saved

/-!
# The guarded frame of the hash of an outpoint

After the first round the frame also holds the value of the stack guard.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame with the guard. -/
structure HashGuarded (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m heap : Memory) : Prop extends HashSaved p lib cell r m heap where
  /-- The guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

end BtcLean.Impl.ISA.RV64.Chain
