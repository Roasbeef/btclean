import BtcLean.Impl.ISA.RV64.Decode.OwnMove
import BtcLean.Impl.ISA.X86.BtcdDecode.TxFrame

/-!
  # The state of the transaction reader of btcd on x86-64

  Between two parts of the function the frame holds the arguments, the script
  buffer is in order and the reader has the bytes that are left.

  Checked claims: `TxState` states the memory between two parts.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now)
open BtcLean.Impl.ISA.RV64.Decode (Arena ArenaOwn BufferAt climb)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The bytes `bs` are left. The function may take `k` from the heap. Each byte pays
for one call and `rate` more, each staged script byte for its copy, and `spare` is
for the rest of the function. -/
structure TxState (G : Program) (S : Given) (r : Nat → Word) (A : Activation) (f : Word)
    (rate spare k : Nat) (W : List (Word × Nat)) (heap : Memory) (s : Arena)
    (bs : List UInt8) : Prop where
  /-- The function runs. -/
  now : Now G.base S A (r 4 + 18446744073709551120#64) (txDepth G) (txFrame r :: txRanges r)
    (txFrame r :: txRanges r) [] k heap
  /-- The script buffer and the other ranges. -/
  own : ArenaOwn G.base S A (r 4 + 18446744073709551120#64) (txFrame r :: txRanges r) W heap
    (r 11) s
  /-- The arguments. -/
  frame : TxFrame G r f heap
  /-- The function can return. -/
  link : Canonical (readLE A.mem (r 4) 8)
  /-- The reader. -/
  buffer : BufferAt G.base S heap (r 1) bs
  /-- All scripts have room. -/
  short : s.used + bs.length ≤ 4000000
  /-- There is enough heap. -/
  budget : climb G.base s.size + 8 * (bs.length * G.fee) + rate * bs.length + 2 * s.used +
    spare ≤ k

end BtcLean.Impl.ISA.X86.BtcdDecode
