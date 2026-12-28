import BtcLean.Impl.ISA.BlockImages.BtcdDecodeAMD64
import BtcLean.Impl.ISA.X86.BtcdDecode.Tables
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The function ReadVarIntBuf during its run

  The function keeps its arguments in the spill area of its caller.

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.X86.Go Wide

/-- The function was entered with the registers `r` and the memory `m`. -/
structure VarIntState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The function is running. -/
  now : Now G.base S ⟨r 4, [(r 4 + 8#64, 48), (r 3, 40), (r 7, 8)], 3 * G.fee, m⟩
    (r 4 + 18446744073709551456#64) (G.deep + 56 + 72)
    [(r 4 + 18446744073709551456#64, 160), (r 4 + 8#64, 48), (r 3, 40), (r 7, 8)]
    [(r 4 + 18446744073709551456#64, 160), (r 4 + 8#64, 48), (r 3, 40), (r 7, 8), (r 4, 8)] []
    (3 * G.fee) heap
  /-- The code is loaded. -/
  code : Linked G.p BtcdDecodeAMD64.image heap
  /-- The registers and the saved words. -/
  mid : Midway G 152 r m u heap
  /-- The reader. -/
  table : readLE heap (r 4 + 8#64) 8 = bufferReaderTable
  /-- Its object. -/
  self : readLE heap (r 4 + 16#64) 8 = r 3
  /-- The scratch buffer. -/
  dest : readLE heap (r 4 + 32#64) 8 = r 7
  /-- Its length. -/
  len : readLE heap (r 4 + 40#64) 8 = 8#64
  /-- Its capacity. -/
  cap : readLE heap (r 4 + 48#64) 8 = 8#64

end BtcLean.Impl.ISA.X86.BtcdDecode
