import BtcLean.Impl.ISA.RV64.Parse.ReaderSite

/-!
  # The ranges of Core's block reader on RV64

  Checked claims: none. This module has definitions only.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Chain Wide

/-- The ranges that the block reader uses are apart. The stream is at `a` and
its bytes are at `b`. A1 has the address of the block. The header takes 80 bytes
of it, and the vector of transactions the next 24. -/
structure BlockSite (p : Permissions) (r : Nat → Word) (a b : Word) (size : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 5264#64, 5264)
  /-- The block. -/
  object : Owned p.readable p.writable 8 (r 11, 104)
  /-- The stream is not on this stack. -/
  one : Apart (r 2 - 5264#64, 5264) (a, 32)
  /-- Its bytes are not on this stack. -/
  two : Apart (r 2 - 5264#64, 5264) (b, size)
  /-- The block is not on this stack. -/
  three : Apart (r 2 - 5264#64, 5264) (r 11, 104)
  /-- The block is not the stream. -/
  four : Apart (r 11, 104) (a, 32)
  /-- It is not among its bytes. -/
  five : Apart (r 11, 104) (b, size)

end BtcLean.Impl.ISA.RV64.Parse
