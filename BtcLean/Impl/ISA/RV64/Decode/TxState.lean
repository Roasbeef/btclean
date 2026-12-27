import BtcLean.Impl.ISA.RV64.Decode.OwnMove
import BtcLean.Impl.ISA.RV64.Decode.TxFrame

/-!
  # The state of btcd's transaction reader between two calls

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function owns the script buffer `s` and the ranges `W`, and the bytes `bs`
are left. It may take `k` from the heap. Each byte pays for one call and `rate` more,
each staged script byte for its copy, and `spare` is for the rest of the function. -/
structure TxState (G : Program) (S : Given) (r : Nat → Word) (A : Activation) (f : Word)
    (rate spare k : Nat) (W : List (Word × Nat)) (heap : Memory) (s : Arena)
    (bs : List UInt8) : Prop where
  /-- The function runs. -/
  now : Now G S A (r 2 + 18446744073709551136#64) (txDepth G) (txFrame r :: txRanges r)
    (txFrame r :: txRanges r) [] k heap
  /-- The script buffer and the other ranges. -/
  own : ArenaOwn G S A (r 2 + 18446744073709551136#64) (txFrame r :: txRanges r) W heap (r 8) s
  /-- The arguments. -/
  frame : TxFrame G r f heap
  /-- The reader. -/
  buffer : BufferAt G S heap (r 12) bs
  /-- All scripts have room. -/
  short : s.used + bs.length ≤ 4000000
  /-- There is enough heap. -/
  budget : climb G s.size + 8 * (bs.length * G.fee) + rate * bs.length + 2 * s.used + spare ≤ k

end BtcLean.Impl.ISA.RV64.Decode
