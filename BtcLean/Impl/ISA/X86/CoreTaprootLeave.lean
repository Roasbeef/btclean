import BtcLean.Impl.ISA.X86.CoreTaprootStart

/-!
  # The way out of the Taproot rules on x86-64

  Each rule that ends the verification stores the result and the status
  word and then jumps to the release of the empty script.

  Checked claims:
  * With the result and the status in place the function returns them.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs value status : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k : Nat} {t : State} {post : State → Prop}

/-- The local variables that no rule changes. The size of the script is
zero. -/
def checkCells (C : ProgramCall) : List (Word × Nat × Word) := (140#64, 4, 0) :: C.cells

/-- The variables lie in the frame. -/
theorem check_fit : programShape.Fits (cellSlots (checkCells C)) := by
  simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The status word is apart from the frame. -/
theorem statusApart (world : ProgramSetting p H lib S base start fs C) {o : Word} {n : Nat}
    (fit : programShape.Fits [(o, n)]) : Apart (C.sp + o, n) (C.err, 4) :=
  (world.fixed.apart (C.err, 4) (by simp [ProgramCall.rest])).mono
    (programShape.slots fit _ (by simp [spots]))

/-- With the result and the status in place the function returns them. -/
theorem leave (world : ProgramSetting p H lib S base start fs C)
    (h : FrameState H S base start programShape C.sp C.rest mine k m (checkCells C) [])
    (site : ProgramSite C fs (programEntry + 300) t) (size : t.regs 0 = 0)
    (keep : Changes ([(C.err, 4)] ++ spots C.sp [(56#64, 1)]) m t.mem)
    (result : readLE t.mem (C.sp + 56#64) 1 = value) (code : readLE t.mem C.err 4 = status)
    (next : ∀ v, ProgramDone p H S base start fs C mine k value status v → Served p lib post v) :
    Served p lib post t := by
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have h1 := h.store (rs := [(C.err, 4)]) (os := [(56#64, 1)]) world.fixed keep
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_left _ own, .refl⟩) (by decide) (by
      simp only [checkCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) check_fit
  have script := emptyScript (h1.cells (140#64, 4, 0) List.mem_cons_self)
  have h2 : FrameState H S base start programShape C.sp C.rest mine k t.mem
      ((56#64, 1, value) :: C.cells) [] :=
    { h1 with cells := List.forall_mem_cons.mpr ⟨result, fun v mem =>
        h1.cells v (List.mem_cons_of_mem _ mem)⟩ }
  exact programRelease world site (by rw [size]; rfl) script h2 code next

end BtcLean.Impl.ISA.X86.CoreTaproot
