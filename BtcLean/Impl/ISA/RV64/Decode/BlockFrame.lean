import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Decode.BlockArgs
import BtcLean.Impl.ISA.RV64.Decode.ScriptPools

/-!
  # The frame of btcd's block reader

  Checked claims:

  * `BlockFrame.same`: calls and stores to other places keep the variables.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The frame has the return address, the arguments, the small buffer at `p`, and the variables
of the function that returns this buffer. -/
structure BlockFrame (G : Program) (S : Given) (r : Nat → Word) (p : Word) (heap : Memory) :
    Prop where
  /-- The code. -/
  code : Linked G.p BtcdDecodeRV64.image heap
  /-- The jumps of the linker. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551320#64) 8 = r 1
  /-- The capacity of the small buffer. -/
  cap : readLE heap (r 2 + 18446744073709551432#64) 8 = 8#64
  /-- The small buffer. -/
  buf : readLE heap (r 2 + 18446744073709551464#64) 8 = p
  /-- The function that returns the small buffer. -/
  back_fn : readLE heap (r 2 + 18446744073709551496#64) 8 = btcdRV64BlockDecodeReturnBase
  /-- Its channel. -/
  back_chan : readLE heap (r 2 + 18446744073709551504#64) 8 = readLE S.start bufferChannel 8
  /-- Its buffer. -/
  back_buf : readLE heap (r 2 + 18446744073709551512#64) 8 = p
  /-- The capacity of its buffer. -/
  back_cap : readLE heap (r 2 + 18446744073709551528#64) 8 = 8#64
  /-- The address of these variables. -/
  back_vars : readLE heap (r 2 + 18446744073709551600#64) 8 = r 2 + 18446744073709551496#64
  /-- The block. -/
  msg : readLE heap (r 2 + 8#64) 8 = r 10
  /-- The methods of the reader. -/
  table : readLE heap (r 2 + 16#64) 8 = bufferReaderTable
  /-- The reader. -/
  self : readLE heap (r 2 + 24#64) 8 = r 12
  /-- The kind of transactions. -/
  enc : readLE heap (r 2 + 36#64) 4 = 2#64

variable {G : Program} {S : Given} {r : Nat → Word} {p : Word} {m heap : Memory}

/-- Calls and stores to other places keep the variables. -/
theorem BlockFrame.same (h : BlockFrame G S r p m) (code : Linked G.p BtcdDecodeRV64.image heap)
    (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (one : Same (r 2 + 18446744073709551320#64, 8) m heap)
    (two : Same (r 2 + 18446744073709551432#64, 8) m heap)
    (three : Same (r 2 + 18446744073709551464#64, 8) m heap)
    (four : Same (r 2 + 18446744073709551496#64, 40) m heap)
    (five : Same (r 2 + 18446744073709551600#64, 8) m heap)
    (six : Same (r 2 + 8#64, 32) m heap) : BlockFrame G S r p heap where
  code := code
  jumps := jumps
  back := (one.read (by region)).trans h.back
  cap := (two.read (by region)).trans h.cap
  buf := (three.read (by region)).trans h.buf
  back_fn := (four.read (by region)).trans h.back_fn
  back_chan := (four.read (by region)).trans h.back_chan
  back_buf := (four.read (by region)).trans h.back_buf
  back_cap := (four.read (by region)).trans h.back_cap
  back_vars := (five.read (by region)).trans h.back_vars
  msg := (six.read (by region)).trans h.msg
  table := (six.read (by region)).trans h.table
  self := (six.read (by region)).trans h.self
  enc := (six.read (by region)).trans h.enc

end BtcLean.Impl.ISA.RV64.Decode
