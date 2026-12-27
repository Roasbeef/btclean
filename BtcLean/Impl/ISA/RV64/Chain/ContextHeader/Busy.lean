import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Frame

/-!
  # The registers during the contextual header checks of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The frame between two checks. The parameters are at `a`, and the header gets
the height `n`. -/
structure Busy (p : Permissions) (lib : Library) (cell a : Word) (n : Nat) (r u : Nat → Word)
    (m : Memory) : Prop extends Frame p lib cell r u m where
  /-- The entry of the previous block. -/
  u9 : u 9 = r 14
  /-- The state. -/
  u18 : u 18 = r 11
  /-- The header. -/
  u19 : u 19 = r 10
  /-- The manager. -/
  u21 : u 21 = r 13
  /-- The parameters. -/
  u24 : u 24 = a
  /-- The height. -/
  height : readLE m (r 2 - 844#64) 4 = BitVec.ofNat 64 n

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
