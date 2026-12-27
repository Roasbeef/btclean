import BtcLean.Impl.ISA.BlockImages.CoreUintAMD64
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # The frame of SetCompact in Core on x86-64

  SetCompact saves six registers and the stack guard. Every path ends with the
  same epilogue.

  Checked claims:
  * `leave_setCompact`: the epilogue returns to the caller with the saved
    registers and the pointer to the number.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m heap : Memory} {r u : Nat → Word}
  {f g : Flags} {rs : List (Word × Nat)} {Q : Memory → Prop}

/-- The frame of the function after the prologue. -/
structure SetCompactFrame (fs : Word) (r : Nat → Word) (m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  u3 : u 3 = r 7
  u4 : u 4 = r 4 - 136#64
  forward : Forward u
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  sg : readLE heap (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8

set_option maxRecDepth 65536 in
/-- The epilogue. -/
theorem leave_setCompact (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 200#64, 200)) (top : Shown (reads p) 8 (r 4, 8))
    (code : Linked p CoreUintAMD64.image heap) (frame : SetCompactFrame fs r m u heap)
    (guarded : readLE heap (fs + 40#64) 8 = readLE m (fs + 40#64) 8)
    (linked : readLE heap (r 4) 8 = readLE m (r 4) 8) (changes : Changes rs m heap) (ok : Q heap) :
    Leads p lib ⟨coreAMD64SetCompactBase + 309#64, u, g, heap, fs⟩
      (Returned saved ⟨coreAMD64SetCompactBase, r, f, m, fs⟩ rs
        fun q heap => q 0 = r 7 ∧ Q heap) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨u3, u4, forward, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .setCompact
  x_run code'
  x_run code'
  x_return
  exact ⟨trivial, ok⟩

end BtcLean.Impl.ISA.X86.Chain
