import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # What `ReadCompactSize` needs from its caller on RV64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of `ReadCompactSize` provides besides the stream. -/
structure CompactSite (p : Permissions) (r : Nat → Word) (a b : Word) (size : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4288#64, 4288)
  /-- The stream is not on this stack. -/
  one : Apart (r 2 - 4288#64, 4288) (a, 32)
  /-- Its bytes are not on this stack either. -/
  two : Apart (r 2 - 4288#64, 4288) (b, size)

end BtcLean.Impl.ISA.RV64.Parse
