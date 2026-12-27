import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # What a reader needs from its caller on x86-64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of a reader provides besides the stream. The reader fills an
object of `fill` bytes at `o`. Its return address is `w`. The stack range has
`full` bytes, of which `deep` are below the return address. -/
structure ReaderSite (p : Permissions) (r : Nat → Word) (w a b o : Word)
    (size deep full fill : Nat) : Prop where
  /-- The return address is canonical. -/
  link : Canonical w
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 deep, full)
  /-- The object. -/
  object : Owned (reads p) (writes p) 8 (o, fill)
  /-- The stream is not on this stack. -/
  one : Apart (r 4 - BitVec.ofNat 64 deep, full) (a, 32)
  /-- Its bytes are not on this stack. -/
  two : Apart (r 4 - BitVec.ofNat 64 deep, full) (b, size)
  /-- The object is not on this stack. -/
  three : Apart (r 4 - BitVec.ofNat 64 deep, full) (o, fill)
  /-- The argument is not on this stack. -/
  four : Apart (r 4 - BitVec.ofNat 64 deep, full) (r 7, 16)
  /-- The object is not the stream. -/
  five : Apart (o, fill) (a, 32)
  /-- It is not among its bytes. -/
  six : Apart (o, fill) (b, size)
  /-- It is not the argument. -/
  seven : Apart (o, fill) (r 7, 16)
  /-- The stream is not the argument. -/
  eight : Apart (a, 32) (r 7, 16)

end BtcLean.Impl.ISA.X86.Parse
