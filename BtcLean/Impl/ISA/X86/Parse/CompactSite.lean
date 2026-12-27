import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The arguments of Core's compact size reader on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of `ReadCompactSize` provides besides the stream. The
return address is `w`. -/
structure CompactSite (p : Permissions) (r : Nat → Word) (w a b : Word) (size : Nat) : Prop where
  /-- The return address is canonical. -/
  link : Canonical w
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4248#64, 4256)
  /-- The stream is not on this stack. -/
  one : Apart (r 4 - 4248#64, 4256) (a, 32)
  /-- Its bytes are not on this stack either. -/
  two : Apart (r 4 - 4248#64, 4256) (b, size)

end BtcLean.Impl.ISA.X86.Parse
