import BtcLean.Impl.ISA.X86.EngineLookupFrame
import BtcLean.Impl.ISA.X86.FetchPrevOutAsk

/-!
  # The x86-64 output lookup up to the allocation of its table

  Checked claims:
  * With a fetcher the lookup reaches the allocator and asks for one pointer for
    each input.
  * All constructor data stays.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.X86.FetchPrevOut (TableCall Spilled)

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m heap model : Memory} {r args : Nat → Word}
  {sp fs vm pair script len cap n rows row itab obj method : Word} {f : Flags}

/-- The lookup asks the allocator for its table. -/
theorem LookupInput.asks (h : LookupInput p live sp m r n rows row itab obj method)
    (data : FrameData p live sp vm pair m r script len cap model heap)
    (support : StackSetup p live sp m) (src : Transaction p live sp (r 7))
    (free : StackClearAt true live sp) (engine : Clear sp vm 440) (array : Clear sp pair 48)
    (fetch : Loaded live sp m btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut
      (UserSpan p.executable btcdAMD64FetchInputPrevOutBase btcdAMD64FetchInputPrevOut.size))
    (read : UserSpan p.readable (lookup sp) 160) (write : UserSpan p.writable (lookup sp) 160)
    (guard : UserSpan p.readable (r 14 + 16) 8) (stable : Span live (r 14 + 16) 8)
    (apart : DisjointRead sp 296 (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < sp.toNat)
    (a4 : args 4 = sp) (a14 : args 14 = r 14) (zero : args 46 = 0 ∧ args 47 = 0)
    (a0 : args 0 = r 7) (a3 : args 3 = r 6) (a1 : args 1 = itab) :
    CheckedArrives p ⟨btcdAMD64FetchInputPrevOutBase, args, f, heap, fs⟩ (fun t =>
      TableCall p (lookup sp) (r 14) fs n t ∧ Spilled heap args (lookup sp) n t.mem ∧
        FrameData p live sp vm pair m r script len cap model t.mem) := by
  have code := fetch.after data.kept
  have field : Span live (r 7 + 16) 8 ∧ DisjointRead sp 296 (r 7 + 16) 8 :=
    ⟨by simpa using src.2.1.field 16 8 (by decide), by simpa using src.2.2.field 16 8 (by decide)⟩
  have few := h.few
  have inside := h.inside
  have big : (n.toInt : Int) = n.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have small : ((r 6).toInt : Int) = (r 6).toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  obtain ⟨low, t, path, pc, stack, base, thread, seg, lo, hi, type, len1, cap1, link, spill⟩ :=
    FetchPrevOut.asks (r := args) (n := n) (f := f) (fs := fs) code.1 code.2.1
      (lookup_apart (free _ _ code.2.2.1 code.2.2.2).clear) write (a4.trans (lookup_top sp).symm)
      (by rw [a14]; exact guard)
      (by rw [a14, lookup_top, data.kept _ _ stable apart]; exact room) (by rw [a1]; exact h.some)
      (by rw [a0]; exact Spend.xSlot src.1 (by decide))
      (by rw [a0]; exact lookup_apart (free _ _ field.1 field.2).clear)
      (by rw [a0, data.kept _ _ field.1 field.2]; exact h.count)
      (by rw [a3]; omega) (by rw [a3]; omega)
  have now := data.inLookup free engine array spill.frame
  have ready := support.after now.kept
  have type' := h.type.after now.kept
  exact ⟨low, t, path, {
    pc := pc
    stack := stack
    base := base
    thread := thread.trans a14
    segment := seg
    zero := ⟨lo.trans zero.1, hi.trans zero.2⟩
    link := ⟨by simpa using read.field 0 8 (by decide), link⟩
    type := type
    size := ⟨len1, cap1⟩
    code := ⟨ready.allocator.1, ready.allocator.2.1⟩
    entry := ⟨type'.1, type'.2.1⟩ }, spill, now⟩

end BtcLean.Impl.ISA.X86.NewEngine
