import BtcLean.Impl.ISA.X86.CoreTaprootEntry
import BtcLean.Impl.ISA.X86.CoreTaprootKeyCode
import BtcLean.Impl.ISA.X86.CoreTaprootKind
import BtcLean.Impl.ISA.X86.WitnessProgramStart

/-!
  # The start of VerifyWitnessProgram for Taproot on x86-64

  Checked claims:
  * The arguments are in the frame, the local script is empty and every field
    of the execution data is marked as unset.
  * With the TAPROOT flag, a program of 32 bytes outside P2SH leads to the
    Taproot rules. Without the flag it leads to the exit with success.
  * An empty witness is an error.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (SpendError)
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

/-- The local variables at the choice of the rules, for a witness of `n`
items. -/
def startCells (C : ProgramCall) (n : Nat) : List (Word × Nat × Word) :=
  execCells ++ (32#64, 8, word n) :: (140#64, 4, 0) :: C.building

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k : Nat} {rows : List StackRow} {u : State} {post : State → Prop}

/-- The empty script in the frame. -/
theorem emptyScript {m : Memory} (zero : readLE m (C.sp + 140#64) 4 = 0) :
    HeapScript m (C.sp + 112#64) (C.sp + 112#64) 0 [] := by
  refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
  rw [BitVec.add_assoc]
  exact zero

/-- The function saves its arguments and chooses the rules. -/
theorem begin (world : ProgramSetting p H lib S base u.mem fs C)
    (input : WitnessInput p H S base vec src rows) (entry : Entry p H S base fs C vec mine k u)
    (size : C.hash.length = 32)
    (next : ∀ v, ProgramSite C fs (if C.flags &&& 131072#64 = 0#64 then programEntry + 449
        else programEntry + 1328) v →
      Kind C vec src rows.length v →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem
        (startCells C rows.length) [] → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨entry, version, bare⟩ := entry
  have linked := world.linked.work fixed.ses entry.work
  have canary := (fixed.ses.canary entry.work).trans world.guard
  have saved := calleeSaved_all.mp entry.saved
  have few := input.items.few
  have first := (entry.work.read (input.own.head 8 (by decide))
    (input.away.heads le_rfl (by decide))).trans input.first
  have last := (entry.work.read (input.own.field 8 8 (by decide))
    (input.away.reads.field 8 8 (by norm_num))).trans input.last
  have away := (input.away.mono fixed.frame.inside).reads
  have state : FrameState H S base u.mem programShape C.sp C.rest mine k u.mem [] [] :=
    .begin (by simp [Cells]) entry.work
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, top, tls, df, -, link, witness, -, program, flags, checker, err, work⟩ := entry
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at top saved witness program flags checker err
  dsimp only at *
  subst pc tls witness
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r0, r3, r7, r9, -, r13, r14, r15, keep, cells⟩ :=
    save (f := f) (fs := fsV) linked fixed.room top fixed.ses.tls (fixed.frame.guard fixed.ses)
      canary link rfl input.read away first last (by omega)
  have h1 := state.changes (rs := []) (os := [(0#64, 736)]) fixed keep (by simp) (by decide) cells
  have h2 : FrameState H S base m programShape C.sp C.rest mine k t.mem
      (startCells C rows.length) [] := by
    refine h1.forget fun v mem => ?_
    simp only [execCells, programCells, flags, program, checker, saved]
    simp only [startCells, execCells, ProgramCall.building, ProgramCall.cells, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto
  have linked := world.linked.work fixed.ses h1.work
  have dfT := path.direction.trans df
  refine .code path ?_
  obtain ⟨pcU, r', f', m', fsV⟩ := t
  dsimp only at *
  subst pcT tlsT
  obtain ⟨_, trail, -⟩ := h1.trail
  have input := world.program.now trail
  have cell (v : Word × Nat × Word) (mem : v ∈ startCells C rows.length) := h2.cells v mem
  have low : (r' 15).truncate 8 = 0#8 := by rw [r15]; bv_decide
  obtain ⟨-, w, path, pcW, tlsW, regs, memW⟩ := kind (f := f') (fs := fsV) (flags := C.flags)
    linked fixed.room frameT (r7.trans version) low
    (cell (56#64, 8, C.program) (by simp [startCells, ProgramCall.building])) input.read
    input.first (size ▸ input.last)
    (cell (52#64, 4, C.flags) (by simp [startCells, ProgramCall.building, ProgramCall.cells]))
    world.flagsWord
  subst memW
  exact .code path (next w ⟨pcW, tlsW, path.direction.trans dfT,
    (regs 4 (by decide) (by decide)).trans topT, (regs 5 (by decide) (by decide)).trans frameT⟩
    ⟨(regs 0 (by decide) (by decide)).trans r0,
      (regs 9 (by decide) (by decide)).trans (r9.trans err),
      (regs 13 (by decide) (by decide)).trans (r13.trans err),
      (regs 14 (by decide) (by decide)).trans r14,
      (congrArg (·.truncate 8) (regs 15 (by decide) (by decide))).trans low,
      (regs 3 (by decide) (by decide)).trans r3⟩ h2)

/-- A witness without items is an error. -/
theorem emptyWitness (world : ProgramSetting p H lib S base start fs C)
    (site : ProgramSite C fs (programEntry + 1328) u) (kind : Kind C vec src 0 u)
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem (startCells C 0) [])
    (next : ∀ v, ProgramDone p H S base start fs C mine k 0 38 v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  have count := h.cells (32#64, 8, word 0) (by simp [startCells])
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, bad⟩ := noItems (f := f) (fs := fsV) linked fixed.room frame kind.status
    world.errSome count world.stored
  exact .code path (programFail world bad (path.direction.trans df) top frame (by decide)
    (h.forget fun v mem => by simp [startCells, ProgramCall.building, mem]) next)

end BtcLean.Impl.ISA.X86.CoreTaproot
