import BtcLean.Impl.ISA.RV64.Parse.RowBlock
import BtcLean.Impl.ISA.X86.Parse.ReaderOwns

/-!
  # The memory that the reader of a transaction needs on x86-64

  Checked claims:
  * `TxSite.reader`: a record in a block of the reader is a place for the
    reader of one witness stack.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (RowBlock)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

/-- What the reader of a transaction needs from its caller. The stream pointer
is in RDI and the shared pointer is at the address in RSI. -/
structure TxSite (p : Permissions) (r : Nat → Word) (w a b : Word) (size : Nat) : Prop where
  /-- The return address is canonical. -/
  link : Canonical w
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4920#64, 4928)
  /-- The shared pointer. -/
  result : Owned (reads p) (writes p) 8 (r 6, 16)
  /-- The stream is not on this stack. -/
  one : Apart (r 4 - 4920#64, 4928) (a, 32)
  /-- Its bytes are not on this stack. -/
  two : Apart (r 4 - 4920#64, 4928) (b, size)
  /-- The shared pointer is not on this stack. -/
  three : Apart (r 4 - 4920#64, 4928) (r 6, 16)
  /-- The argument is not on this stack. -/
  four : Apart (r 4 - 4920#64, 4928) (r 7, 16)
  /-- The shared pointer is not the stream. -/
  five : Apart (r 6, 16) (a, 32)
  /-- It is not among its bytes. -/
  six : Apart (r 6, 16) (b, size)
  /-- It is not the argument. -/
  seven : Apart (r 6, 16) (r 7, 16)
  /-- The stream is not the argument. -/
  eight : Apart (a, 32) (r 7, 16)

variable {p : Permissions} {H : Heap (UserData p)} {w a b h d : Word} {size n : Nat}
  {m heap : Memory} {r : Nat → Word}

/-- A record in a block is a place for the reader of one witness stack. -/
theorem TxSite.reader (s : TxSite p r w a b size)
    (owns : ReaderOwns H r a b (r 6) size 4824 4832 16 m) (block : RowBlock H m d n heap)
    (inside : Part (h, 24) (d, n)) (object : Owned (reads p) (writes p) 8 (h, 24)) :
    ReaderSite p r w a b h size 4824 4832 24 := by
  have ⟨link, stack, _, one, two, _, four, _, _, _, eight⟩ := s
  have part : Part (r 4 - 4824#64, 4832) (r 4 - 4920#64, 4928) := by region
  have low : Owned (reads p) (writes p) 16 (r 4 - 4824#64, 4832) := by region
  exact ⟨link, low, object, one.mono part, two.mono part,
    ((block.apart owns.stack).mono inside).symm, four.mono part,
    (block.apart owns.stream).mono inside, (block.apart owns.bytes).mono inside,
    (block.apart owns.pair).mono inside, eight⟩

end BtcLean.Impl.ISA.X86.Parse
