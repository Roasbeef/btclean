import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.BlockImages.CoreConnectAMD64
import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The frame of Core's witness count for an input on x86-64

Checked claims:

* `InputSaved.copied`: the frame survives a step that keeps its bytes.
* `InputSaved.gone`: it survives a call that may return blocks.
* `input_below`: the frame and a local vector survive stores to the stack below
  them.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (HeldVector Since changes_copy
  changes_frozen changes_parts fixed_copy keeps_copy taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {r : Nat → Word}
  {m mid heap : Memory}

/-- The memory of the function's frame. -/
structure InputSaved (p : Permissions) (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  /-- The code of the function. -/
  code : Linked p CoreConnectAMD64.image heap
  /-- The code of the script reader. -/
  callees : Linked p CoreBlockAMD64.image heap
  /-- The return address. -/
  back : readLE heap (r 4) 8 = readLE m (r 4) 8
  /-- The caller's register 15. -/
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  /-- The caller's register 14. -/
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  /-- The caller's register 13. -/
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  /-- The caller's register 12. -/
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  /-- The caller's register 5. -/
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  /-- The caller's register 3. -/
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  /-- The copy of the guard. -/
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- The frame survives a step that keeps its bytes. -/
theorem InputSaved.copied (h : InputSaved p fs r m mid) (host : Host p lib fs)
    (same : Frozen (user p) mid heap) (frame : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72) :
    InputSaved p fs r m heap := by
  obtain ⟨code, callees, back, s15, s14, s13, s12, s5, s3, sg⟩ := h
  have guard := fixed_copy (p := user p) same host.guardFixed
  have code := code.frozen same
  have callees := callees.frozen same
  constructor <;> x_fact

/-- The frame survives a call that changes other bytes and may return blocks. -/
theorem InputSaved.gone {gone T : List (Word × Nat)} {k : Nat} (h : InputSaved p fs r m mid)
    (host : Host p lib fs) (same : Frozen (user p) mid heap) (step : Since H gone T k mid heap)
    (taken : H.Owned mid (r 4 - 64#64) 72) (apart : ∀ q ∈ gone ++ T, Apart q (r 4 - 64#64, 72)) :
    InputSaved p fs r m heap :=
  h.copied host same (keeps_copy step.keeps taken apart)

/-- The frame and a local vector survive stores to the stack below them. -/
theorem input_below {x vec b : Word} {n c spent : Nat} {data : List UInt8} (host : Host p lib fs)
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392))
    (taken : H.Owned m (r 4 - 4392#64) 4392) (object : Part (vec, 24) (r 4 - 184#64, 184))
    (saved : InputSaved p fs r m mid)
    (held : HeldVector (user p) H (r 4 - 4392#64, 4392) vec m spent data b c mid)
    (changes : Changes [(x, n)] mid heap) (part : Part (x, n) (r 4 - 4392#64, 4208)) :
    InputSaved p fs r m heap ∧
      HeldVector (user p) H (r 4 - 4392#64, 4392) vec m spent data b c heap := by
  have changes := changes_parts (qs := [(r 4 - 4392#64, 4208)]) changes (by simpa using part)
  have low : Part (r 4 - 4392#64, 4208) (r 4 - 4392#64, 4392) := by region
  have gap : Apart (r 4 - 4392#64, 4208) (r 4 - 184#64, 184) := by region
  have still := changes_frozen (p := user p) changes (by simpa using by region)
  have step := Since.changes (H := H) changes
    (by simpa using taken_part (held.since.owned taken) low)
  exact ⟨saved.copied host still (changes_copy changes (by simpa using by region)),
    held.after step still taken (object.trans (by region)) (by simp)
      (by simpa using .inl ⟨low, gap.mono_right object⟩)⟩

end BtcLean.Impl.ISA.X86.Chain
