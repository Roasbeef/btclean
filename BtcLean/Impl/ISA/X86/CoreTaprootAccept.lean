import BtcLean.Impl.ISA.X86.CoreTaprootStart

/-!
  # The exit with success in x86-64 VerifyWitnessProgram

  A program without rules is valid for every witness.

  Checked claims:
  * The status is set to zero and the function returns true.
  * A 32-byte program of version 1 is valid when the TAPROOT flag is off.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs vec src sp err : Word} {C : ProgramCall} {r : Nat → Word} {f : Flags}
  {mine : List (Word × Nat)} {k : Nat} {rows : List StackRow} {u : State} {post : State → Prop}

/-- The status is zero and the result is true. -/
theorem acceptBlock (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 9 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨programEntry + 449, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 317 ∧ t.fsBase = fs ∧ t.regs = r ∧
      t.mem = storeLE 1 (storeLE 4 m err 0) (sp + 56#64) 1) := by
  have ex := (linkedPiece linked .entry).2
  replace linked := (linkedPiece linked .entry).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 449 = Piece.entry.base + 49 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  x86_steps 4 linked ex room [frame, status, none, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The function accepts the witness. -/
theorem programAccept (world : ProgramSetting p H lib S base start fs C)
    (site : ProgramSite C fs (programEntry + 449) u) (status : u.regs 9 = C.err)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.cells [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have own : (C.err, 4) ∈ C.rest := by simp [ProgramCall.rest]
  have gap : Apart (C.sp + 56#64, 1) (C.err, 4) :=
    (fixed.apart _ own).mono (programShape.slots (os := [(56#64, 1)]) (by decide) _
      (by simp [spots]))
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, regs, memT⟩ := acceptBlock (f := f) (fs := fsV) linked fixed.room
    frame status world.errSome world.stored
  have keep : Changes ([(C.err, 4)] ++ spots C.sp [(56#64, 1)]) m t.mem := by
    rw [memT]
    exact ((storeLE_changes (n := 4)).mono (by simp)).trans
      ((storeLE_changes (n := 1)).mono (by simp [spots]))
  have h1 := h.store (rs := [(C.err, 4)]) (os := [(56#64, 1)]) fixed keep
    (List.forall_mem_singleton.mpr ⟨_, List.mem_append_left _ own, .refl⟩) (by decide) (by
      simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide) cells_fit
  have result : readLE t.mem (C.sp + 56#64) 1 = 1 := by rw [memT]; exact StackReads.one ..
  have code : readLE t.mem C.err 4 = 0 := by
    rw [memT]
    exact ((storeLE_changes (n := 1)).read (.single gap.reads)).trans (StackReads.four ..)
  exact .code path (programExit world ⟨pcT, tlsT, path.direction.trans df, regs ▸ top,
    regs ▸ frame⟩ { h1 with cells := List.forall_mem_cons.mpr ⟨result, h1.cells⟩ } code next)

/-- Without the TAPROOT flag every witness is valid. -/
theorem withoutFlag (world : ProgramSetting p H lib S base u.mem fs C)
    (input : WitnessInput p H S base vec src rows) (entry : Entry p H S base fs C vec mine k u)
    (size : C.hash.length = 32) (off : C.flags &&& 131072#64 = 0#64)
    (next : ∀ v, ProgramDone p H S base u.mem fs C mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  refine begin world input entry size fun v site kind h => ?_
  rw [ite_eq_left off] at site
  exact programAccept world site kind.arg
    (h.forget fun v mem => by simp [startCells, ProgramCall.building, mem]) next

end BtcLean.Impl.ISA.X86.CoreTaproot
