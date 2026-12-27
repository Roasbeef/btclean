import BtcLean.Impl.ISA.RV64.Parse.HashEnv

/-!
  # The stream that hashes a transaction in Core on RV64

  Checked claims: none. The module states the needs.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stream object at `q` leads to the hasher at `h`. The function and the
functions that it calls use `deep` bytes below the stack pointer. -/
structure HashSink (p : Permissions) (r : Nat → Word) (q h : Word) (deep : Nat) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - BitVec.ofNat 64 deep, deep)
  /-- The address of the hasher can be read. -/
  stream : Shown p.readable 8 (q + 8#64, 8)
  /-- Its value. -/
  target : readLE m (q + 8#64) 8 = h
  /-- The hasher. -/
  object : Owned p.readable p.writable 8 (h, 104)
  /-- The stream object is not on the stack. -/
  one : Apart (r 2 - BitVec.ofNat 64 deep, deep) (q + 8#64, 8)
  /-- The hasher is not on the stack. -/
  two : Apart (r 2 - BitVec.ofNat 64 deep, deep) (h, 104)
  /-- The hasher is not the stream object. -/
  three : Apart (h, 104) (q + 8#64, 8)

end BtcLean.Impl.ISA.RV64.Parse
