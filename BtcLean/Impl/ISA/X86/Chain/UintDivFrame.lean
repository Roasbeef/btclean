import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The frame of the 256-bit division in Core on x86-64

  The division saves six registers and the stack guard. It leaves through one
  epilogue.

  Checked claims:
  * `leave_uintDiv`: the epilogue returns to the caller with the saved
    registers and the pointer to the quotient.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {Q : Memory → Prop}

/-- What the frame of the function holds. -/
structure UintDivFrame (fs : Word) (r : Nat → Word) (m heap : Memory) : Prop where
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8
  changes : Changes [(r 7, 32), (r 4 - 248#64, 248)] m heap

set_option maxRecDepth 65536 in
/-- The epilogue. -/
theorem leave_uintDiv (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 248#64, 248)) (top : Shown (reads p) 8 (r 4, 8))
    (num : Owned (reads p) (writes p) 4 (r 7, 32)) (back : Apart (r 4, 8) (r 7, 32))
    (code : Linked p CoreUintAMD64.image heap) (u3 : u 3 = r 7) (u4 : u 4 = r 4 - 168#64)
    (forward : Forward u) (frame : UintDivFrame fs r m heap) (ok : Q heap) :
    Leads p lib ⟨coreAMD64UintDivBase + 125#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64UintDivBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 248#64, 248)]
        fun q heap => q 0 = r 7 ∧ Q heap) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨s15, s14, s13, s12, s5, s3, sg, changes⟩ := frame
  have code' := code .uintDiv
  x_run code'
  x_run code'
  x_return
  exact ⟨trivial, ok⟩

end BtcLean.Impl.ISA.X86.Chain
