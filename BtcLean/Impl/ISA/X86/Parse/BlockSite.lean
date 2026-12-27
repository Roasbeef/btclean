import BtcLean.Impl.ISA.X86.Parse.ReaderSite

/-!
  # The ranges of Core's block reader on x86-64

  Checked claims: none. This module has definitions only.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The ranges that the block reader uses are apart. The stream is at `a` and
its bytes are at `b`. RSI has the address of the block. The header takes 80
bytes of it, and the vector of transactions the next 24. -/
structure BlockSite (p : Permissions) (r : Nat → Word) (w a b : Word) (size : Nat) : Prop where
  /-- The return address is canonical. -/
  link : Canonical w
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 5112#64, 5120)
  /-- The block. -/
  object : Owned (reads p) (writes p) 8 (r 6, 104)
  /-- The stream is not on this stack. -/
  one : Apart (r 4 - 5112#64, 5120) (a, 32)
  /-- Its bytes are not on this stack. -/
  two : Apart (r 4 - 5112#64, 5120) (b, size)
  /-- The block is not on this stack. -/
  three : Apart (r 4 - 5112#64, 5120) (r 6, 104)
  /-- The block is not the stream. -/
  four : Apart (r 6, 104) (a, 32)
  /-- It is not among its bytes. -/
  five : Apart (r 6, 104) (b, size)

end BtcLean.Impl.ISA.X86.Parse
