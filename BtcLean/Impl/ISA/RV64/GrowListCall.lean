import BtcLean.Impl.ISA.GoHeap
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SpendImages

/-!
  # The entry of growslice for the script list on RV64

  Step appends the redeem script to a full list of two slice headers. This
  record describes the call. It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The entry condition of growslice for one more header behind a full list of
two headers. -/
structure GrowListCall (p : Permissions) (H : GoHeap) (s : State) : Prop where
  /-- Execution is at the linked entry. -/
  pc : s.pc = btcdRV64GrowSliceBase
  /-- The code is loaded. -/
  loaded : Mapped btcdRV64GrowSliceBase btcdRV64GrowSlice s.mem
  /-- The return address is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The new length, the old capacity and the number of new items. -/
  size : s.regs 11 = 3 ∧ s.regs 12 = 2 ∧ s.regs 13 = 1
  /-- The element type is the slice of bytes. -/
  type : s.regs 14 = btcdRV64ByteSliceTypeBase ∧
    Mapped btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType s.mem
  /-- Its descriptor can be read. -/
  read : Span p.readable btcdRV64ByteSliceTypeBase btcdRV64ByteSliceType.size
  /-- The old array is in use and can be read. -/
  old : Span (H.Safe (s.regs 2) s.mem) (s.regs 10) 48 ∧ Span p.readable (s.regs 10) 48
  /-- The caller leaves room to spill the five arguments. -/
  spill : Span p.writable (s.regs 2 + word 8) 40 ∧ Span p.readable (s.regs 2 + word 8) 40
  /-- The old array lies outside that room. -/
  apart : DisjointRead (s.regs 2 + word 8) 40 (s.regs 10) 48

end BtcLean.Impl.ISA.RV64
