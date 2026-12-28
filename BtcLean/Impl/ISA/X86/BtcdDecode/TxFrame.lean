import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Decode.ReadGlobals
import BtcLean.Impl.ISA.X86.BtcdDecode.TxArgs

/-!
  # The frame of the transaction reader of btcd on x86-64

  The function keeps its arguments in the area of its caller. The frame has one
  more slot for the address of the flag of the witnesses.

  Checked claims:

  * `TxFrame` states the values that stay in the frame and in the arguments.
  * `TxFrame.same`: writes to other places keep them.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.X86.Go Wide

/-- The stack that the callees of the transaction reader need. -/
abbrev txDepth (G : Program) : Nat := G.deep + 560

/-- The frame of the transaction reader, with room for a return address. -/
abbrev txFrame (r : Nat → Word) : Word × Nat := (r 4 + 18446744073709551120#64, 496)

/-- The ranges of the caller that the transaction reader writes. -/
def txRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 + 8#64, 64), (r 0, 64), (r 1, 40), (r 8, 8), (r 11, 72)]

/-- The values that the function keeps. `f` is the address of the flag. -/
structure TxFrame (G : Program) (r : Nat → Word) (f : Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked G.p BtcdDecodeAMD64.image heap
  /-- The address of the flag. -/
  flag : readLE heap (r 4 + 18446744073709551600#64) 8 = f
  /-- The transaction. -/
  tx : readLE heap (r 4 + 8#64) 8 = r 0
  /-- The methods of the reader. -/
  table : readLE heap (r 4 + 16#64) 8 = bufferReaderTable
  /-- The reader. -/
  self : readLE heap (r 4 + 24#64) 8 = r 1
  /-- The kind of transactions. -/
  enc : readLE heap (r 4 + 36#64) 4 = 2#64
  /-- The scratch buffer. -/
  buf : readLE heap (r 4 + 40#64) 8 = r 8
  /-- Its length. -/
  len : readLE heap (r 4 + 48#64) 8 = 8#64
  /-- Its capacity. -/
  cap : readLE heap (r 4 + 56#64) 8 = 8#64
  /-- The script buffer. -/
  arena : readLE heap (r 4 + 64#64) 8 = r 11

variable {G : Program} {r : Nat → Word} {f : Word} {m heap : Memory}

/-- Writes to other places keep the frame. -/
theorem TxFrame.same (h : TxFrame G r f m) (code : Linked G.p BtcdDecodeAMD64.image heap)
    (one : Same (r 4 + 18446744073709551600#64, 8) m heap)
    (two : Same (r 4 + 8#64, 64) m heap) : TxFrame G r f heap where
  code := code
  flag := (one.read (by region)).trans h.flag
  tx := (two.read (by region)).trans h.tx
  table := (two.read (by region)).trans h.table
  self := (two.read (by region)).trans h.self
  enc := (two.read (by region)).trans h.enc
  buf := (two.read (by region)).trans h.buf
  len := (two.read (by region)).trans h.len
  cap := (two.read (by region)).trans h.cap
  arena := (two.read (by region)).trans h.arena

end BtcLean.Impl.ISA.X86.BtcdDecode
