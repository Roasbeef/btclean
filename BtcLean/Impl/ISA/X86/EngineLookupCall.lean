import BtcLean.Impl.ISA.X86.EngineLookupAsk
import BtcLean.Impl.ISA.X86.FetchPrevOutCall

/-!
  # The x86-64 output lookup from its table to the fetcher

  Checked claims:
  * The lookup calls the method of the caller's fetcher with the outpoint of the
    signed input.
  * All constructor data stays.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.FetchPrevOut (FetchCall Asked)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r regs : Nat → Word}
  {sp fs vm pair script len cap n rows row itab obj method : Word} {f : Flags}

/-- The lookup calls the fetcher with the outpoint of the input. -/
theorem LookupInput.calls (h : LookupInput p live sp m r n rows row itab obj method)
    (data : FrameData p live sp vm pair m r script len cap model heap)
    (src : Transaction p live sp (r 7))
    (free : StackClearAt true live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut
      (UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size))
    (read : UserSpan p.readable (lookup sp) 160) (write : UserSpan p.writable (lookup sp) 160)
    (b4 : regs 4 = lookup sp + 8) (b5 : regs 5 = lookup sp + 112) (b14 : regs 14 = r 14)
    (zero : regs 46 = 0 ∧ regs 47 = 0)
    (spills : readLE heap (lookup sp + 128) 8 = r 7 ∧ readLE heap (lookup sp + 136) 8 = r 6 ∧
      readLE heap (lookup sp + 144) 8 = itab ∧ readLE heap (lookup sp + 152) 8 = obj) :
    CheckedArrives p ⟨btcdAMD64FetchInputPrevOutBase + 125, regs, f, heap, fs⟩ (fun t =>
      FetchCall p m (lookup sp) (r 14) fs method obj row t ∧
        Asked heap (lookup sp) (regs 0) row t.mem ∧
        FrameData p live sp vm pair m r script len cap model t.mem) := by
  have code := fetch.after data.kept
  have field (off : Nat) (fits : off + 8 ≤ 64) :
      Span live (r 7 + word off) 8 ∧ DisjointRead sp 296 (r 7 + word off) 8 :=
    ⟨src.2.1.field off 8 fits, src.2.2.field off 8 fits⟩
  have f8 := field 8 (by decide)
  have f16 := field 16 (by decide)
  obtain ⟨low, t, path, pc, stack, base, thread, seg, lo, hi, self, asked⟩ :=
    FetchPrevOut.calls (r := regs) (f := f) (fs := fs) (n := n) (rows := rows) (row := row)
      (method := method) code.1 code.2.1 (lookup_apart (free _ _ code.2.2.1 code.2.2.2).clear)
      read write b4 rfl spills
      ⟨Spend.xSlot src.1 (by decide), (data.kept _ _ f16.1 f16.2).trans h.count⟩
      (by simpa [BitVec.ult] using h.inside)
      ⟨Spend.xSlot src.1 (by decide), lookup_apart (free _ _ f8.1 f8.2).clear,
        (data.kept _ _ f8.1 f8.2).trans h.table⟩
      ⟨h.entry.1, h.entry.lookup free, h.entry.now data⟩
      ⟨h.point.1, lookup_apart (free _ _ h.point.2.1 h.point.2.2).clear⟩
      ⟨h.slot.1.1, h.slot.1.lookup free, h.slot.1.now data⟩ h.slot.2
  exact ⟨low, t, path, {
    pc := pc
    stack := stack
    base := base.trans b5
    thread := thread.trans b14
    segment := seg
    zero := ⟨lo.trans zero.1, hi.trans zero.2⟩
    link := ⟨by simpa using read.field 0 8 (by decide), asked.link⟩
    self := self
    point := fun j lt => (asked.point j lt).trans
      (data.kept.byte h.point.2.1 h.point.2.2 lt) }, asked,
    data.inLookup free engine array asked.frame⟩

end BtcLean.Impl.ISA.X86.NewEngine
