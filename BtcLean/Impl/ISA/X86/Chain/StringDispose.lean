import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.StringAt
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # Returning a string of Core on x86-64

  Checked claims:
  * `leads_dispose`: `_M_dispose` returns the block of a string.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m : Memory} {r : Nat → Word}
  {f : Flags} {fs : Word} {n : Nat} {bs : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- `_M_dispose` returns the block of the string at RDI. -/
theorem leads_dispose (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (link : Canonical (readLE m (r 4) 8))
    (df : Forward r) (stack : Owned (reads p) (writes p) 16 (r 4 - 4104#64, 4104))
    (top : Shown (reads p) 8 (r 4, 8)) (object : Shown (reads p) 8 (r 7, 32))
    (stackTaken : H.Owned m (r 4 - 4104#64) 4104) (gap : Apart (r 4 - 4104#64, 4112) (r 7, 32))
    (text : StringAt (user p) H (r 7) n bs m) :
    Leads p lib ⟨coreAMD64StringDisposeBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64StringDisposeBase, r, f, m, fs⟩ (bs ++ [(r 4 - 4104#64, 4104)])
        fun _ heap => Since H bs [(r 4 - 4104#64, 4104)] 0 m heap) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .stringDispose
  obtain ⟨size, d, ptr, ⟨none, short, at_⟩ | ⟨cap, one, fit, small, room, nonzero, own, live,
    off⟩⟩ := text
  · subst none at_
    x_run code' 80
    x_run code'
    x_run code'
    have step (out : Memory) (new : Changes [(r 4 - 4104#64, 4104)] m out) :
        Since H [] [(r 4 - 4104#64, 4104)] 0 m out := .changes new (by simpa using stackTaken)
    refine leads_have (fun fin => Changes [(r 4 - 4104#64, 4104)] m fin) (by region) fun all => ?_
    exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) (step _ all).keeps
      (step _ all)
  · subst one
    have ne := heap_outside off
    x_run code' 80
    refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
    x_run code'
    x_run code'
    refine leads_pause (known := fun mid => Changes [(r 4 - 4104#64, 4104)] m mid ∧
      readLE mid (r 4) 8 = readLE m (r 4) 8) ⟨by region, by x_fact⟩ ?_
    rintro mid ⟨old, back⟩
    have mine : ∀ q ∈ [(r 4 - 4104#64, 4104)], H.Owned m q.1 q.2 := by simpa using stackTaken
    have block : H.block mid d (cap + 1) := (Heap.same old mine).2.1 ▸ live
    refine handed_tail (leads_delete (n := cap + 1) cover ?_ ?_ ?_ ?_ ?_ ?_ block) ?_ ?_ ?_
      fun _ last _ release => ?_
    · simpa only [↓readPut, back] using link
    · x_side
    · exact stack
    · exact top
    · simp only [↓readPut]
      rw [BitVec.ofNat_add]
    · unfold largeLimit at small
      omega
    · simpa only [↓readPut] using back
    · x_fact
    · x_keeps
    · replace release : H.Release [(r 4 - 4096#64, 4096)] mid last d (cap + 1) := release
      have since : Since H [(d, cap + 1)] [(r 4 - 4104#64, 4104)] 0 m last :=
        (Since.changes old mine).before (.release release) (by simpa using by region)
      exact ⟨since.keeps, since⟩

end BtcLean.Impl.ISA.X86.Chain
