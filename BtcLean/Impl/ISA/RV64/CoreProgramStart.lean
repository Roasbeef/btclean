import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.CoreFrameCalls
import BtcLean.Impl.ISA.RV64.CoreProgramExit
import BtcLean.Impl.ISA.RV64.CoreWitnessInput

/-!
  # The start of VerifyWitnessProgram on RV64

  Checked claims:
  * The arguments are in registers and the local script is empty. This holds
    for every version.
  * The size of the program selects the next block.
  * A program that has neither 20 nor 32 bytes is an error.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

/-- A call of VerifyWitnessProgram for one version, by default version 0, with
the witness at `vec`. -/
structure ProgramEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (C : ProgramCall) (vec : Word) (mine : List (Word × Nat)) (k : Nat) (u : State)
    (version : Word := 0) : Prop where
  /-- The program counter. -/
  pc : u.pc = programEntry
  /-- The return address. -/
  link : u.regs 1 = C.back
  /-- The stack pointer. -/
  top : u.regs 2 = C.sp + 800#64
  /-- The caller's registers. -/
  saved : ∀ j ∈ CoreSha.saved, u.regs j = C.g j
  /-- The first argument is the witness. -/
  witnessArg : u.regs 10 = vec
  /-- The second argument is the version. -/
  versionArg : u.regs 11 = version
  /-- The third argument is the program. -/
  programArg : u.regs 12 = C.program
  /-- The fourth argument is the flag word. -/
  flagsArg : u.regs 13 = C.flags
  /-- The fifth argument is the checker. -/
  checkerArg : u.regs 14 = C.checker
  /-- The sixth argument is the status pointer. -/
  errArg : u.regs 15 = C.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src version nested back o : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n : Nat} {rows : List StackRow} {u : State} {post : State → Prop}

/-- The variables that never change and the size field of the empty local
script. -/
def ProgramCall.entered (C : ProgramCall) : List (Word × Nat × Word) :=
  (176#64, 8, 0) :: C.cells

/-- They are above the stack of the storage calls. -/
theorem entered_clear : Clearance programShape C.entered := by
  simp only [Clearance, ProgramCall.entered, ProgramCall.cells, cellSlots, List.map_cons,
    List.map_nil]
  decide

/-- The slots of the prologue's calls avoid them. -/
private theorem start_apart : ∀ o ∈ [((18446744073709547520#64 : Word), 4096), (553#64, 32),
    (585#64, 1), (592#64, 1), (594#64, 32), (626#64, 1), (672#64, 1)],
    ∀ z ∈ cellSlots C.entered, SlotsApart o z := by
  simp only [ProgramCall.entered, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- Every callee keeps the registers of the prologue. -/
private theorem openingOwn : ∀ v ∈ C.opening src n version nested, v.1 ∈ CoreSha.saved ∨
    v = (2, C.sp) := by
  intro v mem
  rcases List.mem_append.mp mem with mem | mem
  · exact mainOwn v mem
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> simp [CoreSha.saved]

/-- The upper half of a zero word is zero. -/
private theorem upper_zero {m : Memory} {a : Word} (zero : readLE m a 8 = 0) :
    readLE m (a + 4#64) 4 = 0 := by
  have byte (i : Nat) (lt : i < 8) : m (a + word i) = 0 := by
    rw [← readLE_byte m a (w := 8) (by decide) lt, zero]
    simp
  have b4 := byte 4 (by decide)
  have b5 := byte 5 (by decide)
  have b6 := byte 6 (by decide)
  have b7 := byte 7 (by decide)
  simp only [word] at b4 b5 b6 b7
  simp [readLE, BitVec.add_assoc, b4, b5, b6, b7]

/-- An object whose last word is zero is an empty script. -/
theorem emptyScript {m : Memory} {obj : Word} (zero : readLE m (obj + 24#64) 8 = 0) :
    HeapScript m obj obj 0 [] := by
  refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
  have := upper_zero zero
  rwa [BitVec.add_assoc] at this

/-- memset clears 32 bytes of the execution data. -/
private theorem clears (world : ProgramSetting p H lib S base start C)
    (cover : lib.Covers (CoreSha.library p))
    (h : FrameState H S base start programShape C.sp C.rest mine k u.mem C.entered [])
    (pc : u.pc = coreRV64MemsetPLTBase) (link : u.regs 1 = back) (even : back.toNat % 2 = 0)
    (dst : u.regs 10 = C.sp + o) (count : u.regs 12 = 32) (place : o ∈ [(553 : Word), 594])
    (hold : Regs (C.opening src n version nested) u.regs)
    (next : ∀ v, VerifySite (C.opening src n version nested) back v →
      FrameState H S base start programShape C.sp C.rest mine k v.mem C.entered [] →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have top := (groundRegs (headRegs (headRegs hold))).1
  have slot : programShape.Fits [(o, 32)] ∧ SlotsApart (18446744073709547520#64, 4096) (o, 32) ∧
      (o, 32) ∈ [((553#64 : Word), 32), (594#64, 32)] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at place
    rcases place with rfl | rfl <;> decide
  have wide : (u.regs 12).toNat = 32 := congrArg BitVec.toNat count
  have fits : programShape.Fits [((18446744073709547520#64 : Word), 4096), (o, 32)] :=
    List.forall_mem_cons.mpr ⟨by decide, slot.1⟩
  refine h.sha (s := .fill) cover fixed ⟨pc, rfl, link, top, fun _ _ => rfl⟩ even ⟨?_, ?_⟩
    fun v site keep _ => next v ⟨site.pc, returnRegs hold site openingOwn⟩ ?_
  · rw [dst, wide]
    exact fixed.room.own o 32 (slot.1 (o, 32) (List.mem_singleton_self _))
  · rw [dst, wide, CoreSha.Below, call_below top]
    exact (slot.2.1.spots (sp := C.sp) (s := (o, 32))).reads
  · have keep : Changes ([] ++ spots C.sp [(18446744073709547520#64, 4096), (o, 32)]) u.mem
        v.mem := by
      have := keep
      rw [CoreSha.Service.writes, call_below top, dst, wide] at this
      exact this
    refine h.store fixed keep (by simp) fits (fun q mem => start_apart q ?_) entered_clear.fits
    have := slot.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem this ⊢
    rcases mem with rfl | rfl
    · simp
    · rcases this with eq | eq <;> simp [eq]

/-- The function saves its arguments and clears its local variables. -/
theorem programOpen (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base C vec mine k u version)
    (next : ∀ v, VerifySite (C.opening src rows.length version (u.regs 16)) (programEntry + 176) v →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem C.entered [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses entry.work
  have seen := world.seen entry.work
  have few := input.items.few
  have first := (entry.work.read (input.own.head 8 (by decide))
    (input.away.heads le_rfl (by decide))).trans input.first
  have last := (entry.work.read (input.own.field 8 8 (by decide))
    (input.away.reads.field 8 8 (by norm_num))).trans input.last
  have away := (input.away.mono fixed.frame.inside).reads
  have ratio := world.third
  have state : FrameState H S base u.mem programShape C.sp C.rest mine k u.mem [] [] :=
    .begin (by simp [Cells]) entry.work
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, link, top, saved, r10, r11, r12, r13, r14, r15, work⟩ := entry
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, dst, -, count, regs, keep, cells⟩ := programEnter linked fixed.room
    top saved link seen r10 r11 r12 r13 r14 r15 rfl input.read input.even away first last few
    (ratio.now work) ratio.read (ratio.away.mono fixed.frame.inside).reads
  have h1 : FrameState H S base m programShape C.sp C.rest mine k t.mem C.entered [] :=
    state.changes (rs := []) (os := prologueSlots) fixed keep (by simp) (by decide) cells
  refine .code path (clears world cover h1 pcT linkT (by decide) dst count (by decide) regs
    fun v site h2 => ?_)
  have linked := world.linked.work fixed.ses h2.work
  obtain ⟨pcU, r', m'⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, linkT, dst, -, count, regs, keep⟩ := programAgain linked fixed.room regs
  have h3 := h2.store (rs := []) (os := middleSlots) fixed keep (by simp) (by decide)
    (fun o mem => start_apart o (by simp [middleSlots] at mem ⊢; tauto)) entered_clear.fits
  exact .code path (clears world cover h3 pcT linkT (by decide) dst count (by decide) regs next)

/-- The slots that the test of the version writes avoid the variables. -/
private theorem last_apart : ∀ o ∈ lastSlots, ∀ z ∈ cellSlots C.entered, SlotsApart o z :=
  fun o mem => start_apart o (by simp [lastSlots] at mem ⊢; tauto)

/-- The size of the empty local script. -/
theorem entered_empty {m : Memory} (cells : Cells m C.sp C.entered) :
    readLE m (C.sp + 180#64) 4 = 0 := by
  have := upper_zero (cells (176#64, 8, 0) List.mem_cons_self)
  rwa [BitVec.add_assoc] at this

/-- A version above 0 goes on with the tests for other versions. -/
theorem programOther (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base C vec mine k u version) (some : version ≠ 0)
    (next : ∀ v, VerifySite (C.opening src rows.length version (u.regs 16)) (programEntry + 228) v →
      v.regs 14 = 32 →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem C.entered [] →
      Served p lib post v) :
    Served p lib post u := by
  refine programOpen world cover input entry fun v site h => ?_
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  generalize u.regs 16 = nested at *
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, full, keep⟩ := programSkip linked fixed.room regs some
  exact .code path (next t ⟨pcT, regs⟩ full (h.store (rs := []) (os := lastSlots) fixed keep
    (by simp) (by decide) last_apart entered_clear.fits))

/-- The function saves its arguments and tests the size of the program. -/
theorem programStart (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base C vec mine k u)
    (next : ∀ v, VerifySite (C.main src rows.length) (programEntry +
        (if C.hash.length = 32 then 354 else if C.hash.length = 20 then 654 else 212)) v →
      HeapScript v.mem (C.sp + 152#64) (C.sp + 152#64) 0 [] →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem C.cells [] →
      Served p lib post v) :
    Served p lib post u := by
  refine programOpen world cover input entry fun v site h4 => ?_
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h4.work
  generalize u.regs 16 = nested at *
  obtain ⟨_, trail, -⟩ := h4.trail
  have input := world.program.now trail
  have small := input.small
  obtain ⟨pcU, r', m'⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, keep⟩ := programKind linked fixed.room regs input.read input.even
    input.first input.last (input.clear _ List.mem_cons_self).reads (by omega)
  have h5 := h4.store (rs := []) (os := lastSlots) fixed keep (by simp) (by decide)
    last_apart entered_clear.fits
  exact .code path (next t ⟨pcT, regs⟩ (emptyScript (by
    rw [BitVec.add_assoc]
    exact h5.cells _ List.mem_cons_self))
    (h5.forget fun v mem => List.mem_cons_of_mem _ mem))

/-- A program of another size is an error. -/
theorem programWrongSize (world : ProgramSetting p H lib S base u.mem C)
    (cover : lib.Covers (CoreSha.library p)) (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base C vec mine k u)
    (other : C.hash.length ≠ 20) (other' : C.hash.length ≠ 32)
    (next : ∀ v, ProgramDone p H S base u.mem C mine k
      (spendValue (.error SpendError.witnessProgramWrongLength : Except SpendError Unit))
      (spendStatus (.error SpendError.witnessProgramWrongLength : Except SpendError Unit)) v →
      Served p lib post v) :
    Served p lib post u := by
  refine programStart world cover input entry fun v site _ h => ?_
  rw [ite_eq_right other', ite_eq_right other] at site
  have linked := world.linked.work world.fixed.ses h.work
  generalize u.mem = start at *
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, same⟩ := badSize linked regs world.errSome world.stored
  exact .code path (programSet world ⟨pcT, regs⟩ same (by decide) h next)

end BtcLean.Impl.ISA.RV64.CoreWitness
