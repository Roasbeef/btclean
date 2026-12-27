import BtcLean.Impl.ISA.X86.Parse.HashEnv

/-!
  # The places of a call that hashes on x86-64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- A call of a function that appends to the message of the hasher `h`. The
argument `q` points to a stream object that holds `h` at offset 8. The function
and the functions that it calls use `deep` bytes below the return address. -/
structure HashSink (p : Permissions) (r : Nat → Word) (q h : Word) (deep : Nat) (m : Memory) :
    Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack with the return address. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - BitVec.ofNat 64 deep, deep + 8)
  /-- The address of the hasher can be read. -/
  stream : Shown (reads p) 8 (q + 8#64, 8)
  /-- Its value. -/
  target : readLE m (q + 8#64) 8 = h
  /-- The hasher. -/
  object : Owned (reads p) (writes p) 8 (h, 104)
  /-- The stream object is not on the stack. -/
  one : Apart (r 4 - BitVec.ofNat 64 deep, deep + 8) (q + 8#64, 8)
  /-- The hasher is not on the stack. -/
  two : Apart (r 4 - BitVec.ofNat 64 deep, deep + 8) (h, 104)
  /-- The hasher is not the stream object. -/
  three : Apart (h, 104) (q + 8#64, 8)

end BtcLean.Impl.ISA.X86.Parse
