import BtcLean.Impl.ISA.X86.WitnessLaterCode
import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # Programs without a rule in VerifyWitnessProgram on x86-64

  Anyone can spend an output whose witness program has a version without a
  rule. The witness may be anything.

  Checked claims:
  * `programLater`: the function returns success for every version above 0,
    except for a version 1 program of 32 bytes outside P2SH. This holds with
    the flag for upgradable witness programs off.
  * The status word keeps its value.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k version : Nat} {rows : List StackRow} {wrapped : Bool}
  {u : State} {post : State → Prop}

/-- Slots apart from the local script keep it. -/
private theorem scriptKept {m heap : Memory} {o : Word × Nat}
    (script : HeapScript m (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (keep : Changes (spots C.sp [o]) m heap) (gap : SlotsApart o (112#64, 32)) :
    HeapScript heap (C.sp + 112#64) (C.sp + 112#64) 0 [] :=
  have away := gap.spots (sp := C.sp)
  script.after keep (.single away.reads) (.single (away.mono_right (.head (by decide))).reads)

/-- The size field of the local script is zero. -/
private theorem emptySize {m : Memory}
    (script : HeapScript m (C.sp + 112#64) (C.sp + 112#64) 0 []) :
    readLE m (C.sp + 140#64) 4 = 0 := by
  have field : readLE m (C.sp + 112#64 + 28#64) 4 = 0 := script.field
  rwa [BitVec.add_assoc] at field

/-- The result is known, and the function returns. -/
private theorem laterExit (world : ProgramSetting p H lib S base start fs C) {r : Nat → Word}
    {m : Memory} (done : LaterDone r m fs C.sp u) (df : u.directionFlag = false)
    (top : r 4 = C.sp) (frame : r 5 = C.sp + 720#64)
    (script : HeapScript m (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (h : FrameState H S base start programShape C.sp C.rest mine k m C.building [])
    (next : ∀ v status, ProgramDone p H S base start fs C mine k 1 status v →
      Served p lib post v) : Served p lib post u := by
  have gap : ∀ o ∈ [((56#64 : Word), 1)], ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
    simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h1 := (h.forget (news := C.cells) fun v mem => List.mem_cons_of_mem _ mem).store (rs := [])
    (os := [(56#64, 1)]) world.fixed done.mem (by simp) (by decide) gap cells_fit
  exact programRelease world ⟨done.pc, done.tls, df, (done.regs 4 (by decide)).trans top,
    (done.regs 5 (by decide)).trans frame⟩ (value := 1) (data := C.sp + 112#64) (cap := 0)
    (bytes := []) done.size (scriptKept script done.mem (by decide))
    { h1 with cells := List.forall_mem_cons.mpr ⟨done.value, h1.cells⟩ } rfl fun v => next v _

/-- IsPayToAnchor runs, and the function returns with success. -/
private theorem laterAnchor (world : ProgramSetting p H lib S base start fs C)
    (site : ProgramSite C fs (programEntry + 480) u) (off : C.flags &&& 4096#64 = 0)
    (script : HeapScript u.mem (C.sp + 112#64) (C.sp + 112#64) 0 [])
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.building [])
    (next : ∀ v status, ProgramDone p H S base start fs C mine k 1 status v →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, call, object⟩ := laterCall (f := f) (fs := fsV) linked fixed.room top frame
    (h.cells (56#64, 8, C.program) List.mem_cons_self)
  have h1 := h.call fixed building_clear call
  have script1 := scriptKept script (callChanges call) (by decide)
  have linked := world.linked.work fixed.ses h1.work
  obtain ⟨_, trail, -⟩ := h1.trail
  have input := world.program.now trail
  have canary := (fixed.ses.canary h1.work).trans world.guard
  have link := call.link
  have dfT := path.direction.trans df
  have top1 := call.top
  have kept := call.kept
  rw [top1, linkSlot_eq] at link
  rw [linkSlot_eq] at top1
  obtain ⟨pcT, g, f', m', fs'⟩ := t
  obtain ⟨pc, tls, -, -, -⟩ := call
  dsimp only at *
  subst pc tls
  refine .code path ?_
  obtain ⟨-, w, path, done⟩ := anchorTest (f := f') (fs := fs') linked fixed.room top1
    fixed.ses.tls canary (fixed.frame.guard fixed.ses) link (by decide) object input.read
    (input.clear _ List.mem_cons_self).reads input.first input.last (by have := input.small; omega)
    input.readData
  refine .code path ?_
  have gap : ∀ o ∈ [((18446744073709551592#64 : Word), 24)], ∀ z ∈ cellSlots C.building,
      SlotsApart o z := by
    simp only [ProgramCall.building, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  have h2 := h1.store (rs := []) (os := [(18446744073709551592#64, 24)]) fixed done.mem (by simp)
    (by decide) gap building_clear.fits
  have script2 := scriptKept script1 done.mem (by decide)
  have linked := world.linked.work fixed.ses h2.work
  have dfW := path.direction.trans dfT
  have frameW := (done.regs 5 (by decide)).trans ((kept 5 (by decide)).trans frame)
  have topW := done.top
  have value := done.value
  obtain ⟨pcW, g2, f2, m2, fs2⟩ := w
  obtain ⟨pc, tls, -, -, -, -⟩ := done
  dsimp only at *
  subst pc tls
  obtain ⟨-, y, path, done⟩ := laterAnswer (f := f2) (fs := fs2) linked fixed.room frameW
    (emptySize script2) (h2.cells (52#64, 4, C.flags)
      (by simp [ProgramCall.building, ProgramCall.cells])) off value
  exact .code path (laterExit world done (path.direction.trans dfW) topW frameW script2 h2 next)

/-- For a program without a rule the function returns success. -/
theorem programLater (world : ProgramSetting p H lib S base u.mem fs C)
    (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base fs C vec mine k u (word version)) (some : version ≠ 0)
    (few : version < 2 ^ 32) (nested : (readLE u.mem (C.sp + 736#64) 4).truncate 8 =
      if wrapped then 1#8 else 0#8)
    (free : ¬(version = 1 ∧ C.hash.length = 32 ∧ wrapped = false))
    (off : C.flags &&& 4096#64 = 0)
    (next : ∀ v status, ProgramDone p H S base u.mem fs C mine k 1 status v →
      Served p lib post v) : Served p lib post u := by
  refine programOpen world input entry fun v site opened script h => ?_
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have object := world.program.now trail
  have small := object.small
  have low : (v.regs 15).truncate 8 = if wrapped then 1#8 else 0#8 := by
    rw [opened.nested, ← nested]
    bv_decide
  have value := opened.version
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, pcW, tlsW, regs, memW⟩ := laterRoute (f := f) (fs := fsV) linked fixed.room
    frame value some few low free (h.cells (56#64, 8, C.program) List.mem_cons_self) object.read
    object.first object.last (by omega) (h.cells (52#64, 4, C.flags)
      (by simp [ProgramCall.building, ProgramCall.cells])) off
  have dfW := path.direction.trans df
  have topW := (regs 4 (by decide) (by decide)).trans top
  have frameW := (regs 5 (by decide) (by decide)).trans frame
  refine .code path ?_
  cases wrapped
  · exact laterAnchor world ⟨pcW, tlsW, dfW, topW, frameW⟩ off (memW ▸ script) (memW ▸ h) next
  · obtain ⟨pcT, g, f', m', fs'⟩ := w
    dsimp only at *
    subst memW pcW tlsW
    obtain ⟨-, y, path, done⟩ := laterAccept (f := f') (fs := fs') linked fixed.room frameW
      (emptySize script)
    exact .code path (laterExit world done (path.direction.trans dfW) topW frameW script h next)

end BtcLean.Impl.ISA.X86.Witness
