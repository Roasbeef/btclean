import BtcLean.Impl.ISA.RV64.Parse.Parsed

/-!
  # What the script reader needs from its caller on RV64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of the script reader provides besides the stream. The empty
script object is at `o`. -/
structure ScriptSite (p : Permissions) (r : Nat → Word) (a b o : Word) (size : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4448#64, 4448)
  /-- The object. -/
  object : Owned p.readable p.writable 8 (o, 32)
  /-- The stream is not on this stack. -/
  one : Apart (r 2 - 4448#64, 4448) (a, 32)
  /-- Its bytes are not on this stack. -/
  two : Apart (r 2 - 4448#64, 4448) (b, size)
  /-- The object is not on this stack. -/
  three : Apart (r 2 - 4448#64, 4448) (o, 32)
  /-- The argument is not on this stack. -/
  four : Apart (r 2 - 4448#64, 4448) (r 10, 16)
  /-- The object is not the stream. -/
  five : Apart (o, 32) (a, 32)
  /-- It is not among its bytes. -/
  six : Apart (o, 32) (b, size)
  /-- It is not the argument. -/
  seven : Apart (o, 32) (r 10, 16)
  /-- The stream is not the argument. -/
  eight : Apart (a, 32) (r 10, 16)

end BtcLean.Impl.ISA.RV64.Parse
