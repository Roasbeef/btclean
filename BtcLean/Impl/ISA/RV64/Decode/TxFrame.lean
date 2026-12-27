import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Decode.BufferAt
import BtcLean.Impl.ISA.RV64.Decode.ReadGlobals
import BtcLean.Impl.ISA.RV64.Decode.ReaderTable
import BtcLean.Impl.ISA.RV64.Decode.TxArgs

/-!
  # The stack frame of btcd's transaction reader

  The function `(*MsgTx).btcDecode` keeps its arguments in the area of its caller and
  its own variables in a frame of 480 bytes.

  Checked claims:

  * `TxFrame.same`: calls and stores to other places keep the arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The depth of the calls of the transaction reader. -/
abbrev txDepth (G : Program) : Nat := G.deep + 48 + 64 + 152 + 176 + 80

/-- The frame of the function. -/
abbrev txFrame (r : Nat → Word) : Word × Nat := (r 2 + 18446744073709551136#64, 480)

/-- The frame has the return address and the arguments. The flag is at `f`. -/
structure TxFrame (G : Program) (r : Nat → Word) (f : Word) (heap : Memory) : Prop where
  /-- The code. -/
  code : Linked G.p BtcdDecodeRV64.image heap
  /-- The jumps of the linker. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551136#64) 8 = r 1
  /-- The address of the flag. -/
  flag : readLE heap (r 2 + 18446744073709551608#64) 8 = f
  /-- The transaction. -/
  tx : readLE heap (r 2 + 8#64) 8 = r 10
  /-- The methods of the reader. -/
  table : readLE heap (r 2 + 16#64) 8 = bufferReaderTable
  /-- The reader. -/
  self : readLE heap (r 2 + 24#64) 8 = r 12
  /-- The kind of transactions. -/
  enc : readLE heap (r 2 + 36#64) 4 = 2#64
  /-- The scratch buffer. -/
  buf : readLE heap (r 2 + 40#64) 8 = r 15
  /-- Its length. -/
  len : readLE heap (r 2 + 48#64) 8 = 8#64
  /-- Its capacity. -/
  cap : readLE heap (r 2 + 56#64) 8 = 8#64
  /-- The script buffer. -/
  arena : readLE heap (r 2 + 64#64) 8 = r 8

variable {G : Program} {r : Nat → Word} {f : Word} {m heap : Memory}

/-- Calls and stores to other places keep the arguments. -/
theorem TxFrame.same (h : TxFrame G r f m) (code : Linked G.p BtcdDecodeRV64.image heap)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (one : Same (r 2 + 18446744073709551136#64, 8) m heap)
    (two : Same (r 2 + 18446744073709551608#64, 8) m heap)
    (three : Same (r 2 + 8#64, 64) m heap) : TxFrame G r f heap where
  code := code
  jumps := jumps
  back := (one.read (by region)).trans h.back
  flag := (two.read (by region)).trans h.flag
  tx := (three.read (by region)).trans h.tx
  table := (three.read (by region)).trans h.table
  self := (three.read (by region)).trans h.self
  enc := (three.read (by region)).trans h.enc
  buf := (three.read (by region)).trans h.buf
  len := (three.read (by region)).trans h.len
  cap := (three.read (by region)).trans h.cap
  arena := (three.read (by region)).trans h.arena

end BtcLean.Impl.ISA.RV64.Decode
