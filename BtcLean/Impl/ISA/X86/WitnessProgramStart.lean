import BtcLean.Impl.ISA.X86.ScriptHashResult
import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The start of VerifyWitnessProgram on x86-64

  Checked claims:
  * The arguments are in the frame and the local script is empty.
  * The size of the program selects the next block.
  * A program that has neither 20 nor 32 bytes is an error.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The witness of an input: the vector at `vec` holds the items `rows`. -/
structure WitnessInput (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (vec src : Word) (rows : List StackRow) : Prop where
  /-- The first two fields can be read. -/
  read : UserSpan p.readable vec 16
  /-- They are in use. -/
  own : H.Owned base vec 16
  /-- They are not on the stack. -/
  away : Apart S (vec, 16)
  /-- The start of the items. -/
  first : readLE base vec 8 = src
  /-- The end of the items. -/
  last : readLE base (vec + 8#64) 8 = src + word (24 * rows.length)
  /-- The items. -/
  items : RowsInput H p.readable S base src rows

/-- A call of VerifyWitnessProgram for one version, by default version 0, with
the witness at `vec`. -/
structure ProgramEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs : Word) (C : ProgramCall) (vec : Word) (mine : List (Word × Nat)) (k : Nat) (u : State)
    (version : Word := 0) : Prop where
  /-- The program counter. -/
  pc : u.pc = programEntry
  /-- The stack pointer. -/
  top : u.regs 4 = C.sp + 728#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = C.g j
  /-- The return address. -/
  link : readLE u.mem (C.sp + 728#64) 8 = C.back
  /-- The first argument is the witness. -/
  witnessArg : u.regs 7 = vec
  /-- The second argument is the version. -/
  versionArg : ((u.regs 6).truncate 32).zeroExtend 64 = version
  /-- The third argument is the program. -/
  programArg : u.regs 2 = C.program
  /-- The fourth argument is the flag word. -/
  flagsArg : ((u.regs 1).truncate 32).zeroExtend 64 = C.flags
  /-- The fifth argument is the checker. -/
  checkerArg : u.regs 8 = C.checker
  /-- The sixth argument is the status pointer. -/
  errArg : u.regs 9 = C.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

/-- The registers after the size test. R13 has the status pointer and R14
the witness items. -/
structure ProgramKind (C : ProgramCall) (src : Word) (n : Nat) (v : State) : Prop where
  /-- The size of all headers. -/
  bytes : v.regs 0 = word (24 * n)
  /-- The status pointer, still in its argument register. -/
  arg : v.regs 9 = C.err
  /-- The number of items. -/
  count : v.regs 12 = word n
  /-- The status pointer. -/
  status : v.regs 13 = C.err
  /-- The items. -/
  items : v.regs 14 = src
  /-- XMM0 is clear. -/
  low : v.regs 16 = 0
  /-- So is its upper half. -/
  high : v.regs 17 = 0

/-- The registers before the tests on the version. -/
structure ProgramOpen (C : ProgramCall) (src version nested : Word) (n : Nat) (v : State) : Prop
    where
  /-- The registers that the rules of version 0 use. -/
  kind : ProgramKind C src n v
  /-- The program. -/
  object : v.regs 6 = C.program
  /-- The version. -/
  version : v.regs 7 = version
  /-- The argument for P2SH. -/
  nested : v.regs 15 = (nested.truncate 32).zeroExtend 64

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src version : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k : Nat} {rows : List StackRow} {u : State} {post : State → Prop}

/-- The empty script in the frame. -/
private theorem emptyScript {m : Memory} (zero : readLE m (C.sp + 140#64) 4 = 0) :
    HeapScript m (C.sp + 112#64) (C.sp + 112#64) 0 [] := by
  refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
  rw [BitVec.add_assoc]
  exact zero

/-- The function saves its arguments. -/
theorem programOpen (world : ProgramSetting p H lib S base u.mem fs C)
    (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base fs C vec mine k u version)
    (next : ∀ v, ProgramSite C fs (programEntry + 183) v →
      ProgramOpen C src version (readLE u.mem (C.sp + 736#64) 4) rows.length v →
      HeapScript v.mem (C.sp + 112#64) (C.sp + 112#64) 0 [] →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem C.building [] →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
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
  obtain ⟨pc, top, tls, df, -, link, witness, version, program, flags, checker, err, work⟩ := entry
  dsimp only at *
  subst pc tls witness
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r0, r6, r7, r9, r12, r13, r14, r15, r16, r17, keep,
    cells⟩ := programSave (f := f) (fs := fsV) linked fixed.room top fixed.ses.tls
      (fixed.frame.guard fixed.ses) canary link rfl input.read away first last (by omega)
  have h1 := state.changes (rs := []) (os := [(0#64, 736)]) fixed keep (by simp) (by decide) cells
  have script : HeapScript t.mem (C.sp + 112#64) (C.sp + 112#64) 0 [] :=
    emptyScript (h1.cells (140#64, 4, 0) (by simp [programCells]))
  have h2 : FrameState H S base m programShape C.sp C.rest mine k t.mem C.building [] := by
    refine h1.forget fun v mem => ?_
    simp only [programCells, flags, program, checker, saved]
    simp only [ProgramCall.building, ProgramCall.cells, List.mem_cons, List.not_mem_nil,
      or_false] at mem ⊢
    tauto
  exact .code path (next t ⟨pcT, tlsT, path.direction.trans df, topT, frameT⟩
    ⟨⟨r0, r9.trans err, r12, r13.trans err, r14, r16, r17⟩, r6.trans program, r7.trans version,
      r15⟩ script h2)

/-- For version 0 it also tests the size of the program. -/
theorem programStart (world : ProgramSetting p H lib S base u.mem fs C)
    (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base fs C vec mine k u)
    (next : ∀ v, ProgramSite C fs (if C.hash.length = 32 then programEntry + 368
        else if C.hash.length = 20 then programEntry + 544 else programEntry + 214) v →
      ProgramKind C src rows.length v → HeapScript v.mem (C.sp + 112#64) (C.sp + 112#64) 0 [] →
      FrameState H S base u.mem programShape C.sp C.rest mine k v.mem C.building [] →
      Served p lib post v) :
    Served p lib post u := by
  refine programOpen world input entry fun v site opened script h => ?_
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.work
  obtain ⟨_, trail, -⟩ := h.trail
  have input := world.program.now trail
  have small := input.small
  obtain ⟨⟨r0, r9, r12, r13, r14, r16, r17⟩, object, version, -⟩ := opened
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, w, path, pcW, tlsW, regs, memW⟩ := programKind (f := f) (fs := fsV) linked
    version object input.read input.first input.last (by omega)
  subst memW
  exact .code path (next w ⟨pcW, tlsW, path.direction.trans df, (regs 4 (by decide)).trans top,
    (regs 5 (by decide)).trans frame⟩ ⟨(regs 0 (by decide)).trans r0, (regs 9 (by decide)).trans r9,
      (regs 12 (by decide)).trans r12, (regs 13 (by decide)).trans r13,
      (regs 14 (by decide)).trans r14, (regs 16 (by decide)).trans r16,
      (regs 17 (by decide)).trans r17⟩ script h)

/-- A program of another size is an error. -/
theorem programWrongSize (world : ProgramSetting p H lib S base u.mem fs C)
    (input : WitnessInput p H S base vec src rows)
    (entry : ProgramEntry p H S base fs C vec mine k u)
    (other : C.hash.length ≠ 20) (other' : C.hash.length ≠ 32)
    (next : ∀ v, ProgramDone p H S base u.mem fs C mine k
      (spendValue (.error SpendError.witnessProgramWrongLength : Except SpendError Unit))
      (spendStatus (.error SpendError.witnessProgramWrongLength : Except SpendError Unit)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  refine programStart world input entry fun v site kind _ h => ?_
  rw [ite_eq_right other', ite_eq_right other] at site
  have linked := world.linked.work fixed.ses h.work
  generalize u.mem = start at *
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  obtain ⟨pc, tls, df, top, frame⟩ := site
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, bad⟩ := badSize (f := f) (fs := fsV) linked fixed.room frame kind.arg
    kind.status world.errSome world.stored
  exact .code path (programFail world bad (path.direction.trans df) top frame (by decide)
    (h.forget fun v mem => List.mem_cons_of_mem _ mem) next)

end BtcLean.Impl.ISA.X86.Witness
