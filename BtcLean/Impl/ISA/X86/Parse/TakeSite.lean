import BtcLean.Impl.ISA.X86.Parse.TakeCalls

/-!
  # The places of the constructor of a transaction on x86-64

  The caller gives the constructor an object to fill and a mutable transaction to take.

  Checked claims: none. This module states what `leads_takeTx` assumes about these places.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The places of the constructor. The object is at RDI and the source at RSI. -/
structure TakeSite (p : Permissions) (r : Nat → Word) (w : Word) : Prop where
  /-- The return address is canonical. -/
  link : Canonical w
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4568#64, 4576)
  /-- The object. -/
  object : Owned (reads p) (writes p) 8 (r 7, 128)
  /-- The source. -/
  source : Owned (reads p) (writes p) 8 (r 6, 56)
  /-- The object is not on the stack. -/
  one : Apart (r 4 - 4568#64, 4576) (r 7, 128)
  /-- The source is not on the stack. -/
  two : Apart (r 4 - 4568#64, 4576) (r 6, 56)
  /-- The source is not the object. -/
  three : Apart (r 6, 56) (r 7, 128)

end BtcLean.Impl.ISA.X86.Parse
