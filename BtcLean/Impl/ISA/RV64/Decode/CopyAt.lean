import BtcLean.Impl.ISA.RV64.Decode.CutAny

/-!
  # The transaction reader while it copies the scripts

  Checked claims:

  * `CopyAt.over`: a state with other ranges for the same addresses.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The function runs, the reader has the bytes `bs` left, and `k` bytes of the heap may
still be used. The ranges `W` belong to the transaction. -/
structure CopyAt (G : Program) (S : Given) (r : Nat → Word) (A : Activation) (f : Word) (k : Nat)
    (W : List (Word × Nat)) (heap : Memory) (s : Arena) (bs : List UInt8) : Prop where
  /-- The function runs. -/
  now : Now G S A (r 2 + 18446744073709551136#64) (txDepth G) (txFrame r :: txRanges r)
    (txFrame r :: txRanges r) [] k heap
  /-- The script buffer and the other ranges. -/
  own : ArenaOwn G S A (r 2 + 18446744073709551136#64) (txFrame r :: txRanges r) W heap (r 8) s
  /-- The arguments. -/
  frame : TxFrame G r f heap
  /-- The reader. -/
  buffer : BufferAt G S heap (r 12) bs

variable {G : Program} {S : Given} {r : Nat → Word} {A : Activation} {f : Word} {k : Nat}
  {V W : List (Word × Nat)} {m : Memory} {s : Arena} {bs : List UInt8}

/-- A state with other ranges for the same addresses. -/
theorem CopyAt.over (h : CopyAt G S r A f k W m s bs) (sub : Inside V W)
    (pairs : V.Pairwise Apart) : CopyAt G S r A f k V m s bs :=
  { h with own := h.own.over sub pairs }

/-- The ranges of a state do not meet. -/
theorem CopyAt.pairs (h : CopyAt G S r A f k W m s bs) : W.Pairwise Apart :=
  (List.pairwise_append.mp (List.pairwise_append.mp h.own.pairs).2.1).2.1

end BtcLean.Impl.ISA.RV64.Decode
