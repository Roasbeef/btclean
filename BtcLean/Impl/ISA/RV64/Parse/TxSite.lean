import BtcLean.Impl.ISA.RV64.Parse.ReaderOwns
import BtcLean.Impl.ISA.RV64.Parse.RowBlock

/-!
  # The places that Core's transaction reader uses on RV64

  Checked claims:
  * `TxSite.reader`: a new block has a place for the reader of a witness stack.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Chain Wide

/-- The ranges that the transaction reader uses are apart. The stream is at
`a` and its bytes are at `b`. A0 has the address of the argument, which points
to the stream, and A1 has the address of the shared pointer for the result. -/
structure TxSite (p : Permissions) (r : Nat → Word) (a b : Word) (size : Nat) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4992#64, 4992)
  /-- The shared pointer. -/
  result : Owned p.readable p.writable 8 (r 11, 16)
  /-- The stream is not on this stack. -/
  one : Apart (r 2 - 4992#64, 4992) (a, 32)
  /-- Its bytes are not on this stack. -/
  two : Apart (r 2 - 4992#64, 4992) (b, size)
  /-- The shared pointer is not on this stack. -/
  three : Apart (r 2 - 4992#64, 4992) (r 11, 16)
  /-- The argument is not on this stack. -/
  four : Apart (r 2 - 4992#64, 4992) (r 10, 16)
  /-- The shared pointer is not the stream. -/
  five : Apart (r 11, 16) (a, 32)
  /-- It is not among its bytes. -/
  six : Apart (r 11, 16) (b, size)
  /-- It is not the argument. -/
  seven : Apart (r 11, 16) (r 10, 16)
  /-- The stream is not the argument. -/
  eight : Apart (a, 32) (r 10, 16)

variable {p : Permissions} {H : Heap (Data p)} {r : Nat → Word} {a b d h : Word}
  {size n o : Nat} {m heap : Memory}

/-- The place of 24 bytes in a new block. -/
theorem TxSite.reader (s : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (block : RowBlock H m d n heap) (inside : Part (h, 24) (d, n))
    (object : Owned p.readable p.writable 8 (h, 24)) : ReaderSite p r a b h size 4992 24 := by
  have ⟨link, stack, _, one, two, _, four, _, _, _, eight⟩ := s
  exact ⟨link, stack, object, one, two, ((block.apart owns.stack).mono inside).symm, four,
    (block.apart owns.stream).mono inside, (block.apart owns.bytes).mono inside,
    (block.apart owns.pair).mono inside, eight⟩

end BtcLean.Impl.ISA.RV64.Parse
