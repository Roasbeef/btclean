import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Decode.ReadLoop

/-!
  # The function ReadVarIntBuf during its run

  The function keeps its arguments in the spill area of its caller.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function was entered with the registers `r` and the memory `m`. -/
structure VarIntState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The function is running. -/
  now : Now G S ⟨r 2, [(r 2 + 8#64, 48), (r 11, 40), (r 13, 8)], 3 * G.fee, m⟩
    (r 2 + 18446744073709551464#64) (G.deep + 48 + 64)
    [(r 2 + 18446744073709551464#64, 152), (r 2 + 8#64, 48), (r 11, 40), (r 13, 8)]
    [(r 2 + 18446744073709551464#64, 152), (r 2 + 8#64, 48), (r 11, 40), (r 13, 8)] []
    (3 * G.fee) heap
  /-- The code is loaded. -/
  code : Linked G.p BtcdDecodeRV64.image heap
  /-- So are the jumps to the runtime. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551464#64) 8 = r 1
  /-- The stack pointer. -/
  top : u 2 = r 2 + 18446744073709551464#64
  /-- The goroutine. -/
  thread : u 27 = G.thread
  /-- The reader. -/
  table : readLE heap (r 2 + 8#64) 8 = bufferReaderTable
  /-- Its object. -/
  self : readLE heap (r 2 + 16#64) 8 = r 11
  /-- The scratch buffer. -/
  dest : readLE heap (r 2 + 32#64) 8 = r 13
  /-- Its length. -/
  len : readLE heap (r 2 + 40#64) 8 = 8#64
  /-- Its capacity. -/
  cap : readLE heap (r 2 + 48#64) 8 = 8#64

end BtcLean.Impl.ISA.RV64.Decode
