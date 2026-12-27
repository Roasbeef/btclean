import BtcLean.Impl.ISA.Spend.WitnessItems
import BtcLean.Impl.ISA.X86.WitnessScriptVerdict

/-!
  # ExecuteWitnessScript on x86-64 agrees with the reference

  The proof runs the function for version 0 from its first instruction to
  its return. It uses only the result of EvalScript for the script and the
  items, so it holds for every kind of script for which this is known.

  Checked claims:
  * The return value and the status are those of the reference rule.
  * All blocks of the function go back to the storage.
  * One storage request is made for each item and one for all headers.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Spend (ItemsFit)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (EvalRuns)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError)
open StackBlock (spots)

/-- A call of ExecuteWitnessScript for version 0 with the items `rows` at
`src`. -/
structure ExecuteEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (fs : Word) (C : ExecuteCall) (src : Word) (rows : List StackRow)
    (mine : List (Word × Nat)) (k : Nat) (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = executeEntry
  /-- The stack pointer. -/
  top : u.regs 4 = C.sp + 152#64
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- The direction flag is clear. -/
  direction : u.directionFlag = false
  /-- The caller's registers. -/
  saved : ∀ j ∈ calleeSaved, u.regs j = C.g j
  /-- The return address. -/
  link : readLE u.mem (C.sp + 152#64) 8 = C.back
  /-- The first argument is the start of the items. -/
  itemsArg : u.regs 7 = src
  /-- The second argument is their number. -/
  countArg : u.regs 6 = word rows.length
  /-- The third argument is the script. -/
  scriptArg : u.regs 2 = C.script
  /-- The fourth argument is the flag word. -/
  flagsArg : ((u.regs 1).truncate 32).zeroExtend 64 = C.flags
  /-- The fifth argument is the signature version. -/
  versionArg : ((u.regs 8).truncate 32).zeroExtend 64 = C.version
  /-- The sixth argument is the checker. -/
  checkerArg : u.regs 9 = C.checker
  /-- The first argument on the stack is the execution data. -/
  execArg : readLE u.mem (C.sp + 160#64) 8 = C.exec
  /-- The second one is the status pointer. -/
  errArg : readLE u.mem (C.sp + 168#64) 8 = C.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out src dst : Word} {C : ExecuteCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {rows done : List StackRow}
  {items : List (List UInt8)} {u : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The script runs on the new stack, and the function returns. -/
private theorem runs_items (world : ExecuteSetting p H lib S base start fs C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base fs C.flags C.checker C.version C.code items cost result)
    (old : C.version = 1)
    (h : ExecuteStage H S base start C mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items) (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (pc : u.pc = executeEntry + 760) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp) (frame : u.regs 5 = C.sp + 144#64) (script : u.regs 14 = C.script)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fit : ItemsFit items := by
    rw [← same]
    intro item mem
    rw [stackItems, List.mem_reverse, List.mem_map] at mem
    obtain ⟨row, mem, rfl⟩ := mem
    exact short row mem
  have rule : itemsRule items result = leftRule result := ite_eq_right fun long => by
    obtain ⟨item, mem, gt⟩ := List.any_eq_true.mp long
    exact absurd (fit item mem) (by simpa using gt)
  rw [rule] at next
  exact runItems world (runs fit) old h same short pc tls df top frame script
    fun v out cap rows pc tls df top frame value code left short h =>
      executeVerdict world h short pc tls df top frame value code left next

/-- The lengths are tested. A long item ends the function. -/
private theorem tests_items (world : ExecuteSetting p H lib S base start fs C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base fs C.flags C.checker C.version C.code items cost result)
    (old : C.version = 1)
    (some : rows ≠ []) (count : done.length = rows.length) (few : rows.length ≤ 8000512)
    (block : out ≠ 0)
    (h : ExecuteCopy H S base start C mine (k + cost) u.mem out (out + word (24 * rows.length))
      rows done [])
    (same : stackItems rows = items) (last : u.regs 0 = out + word (24 * rows.length))
    (site : RowSite C fs (src + word (24 * rows.length)) (src + word (24 * rows.length))
      (executeEntry + 320) u)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have pos := List.length_pos_iff.mpr some
  have items' := (copy_items count h).trans same
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, tls, df, top, frame, -, r14, -⟩ := site
  dsimp only at *
  subst pc tls
  have at_ {v : Word × Nat × Word} (mem : v ∈ C.copying out (out + word (24 * rows.length))
      rows.length) := h.state.cells v mem
  obtain ⟨-, t, path, pcT, tlsT, r13, regs, keep⟩ := checkStart (f := f) (fs := fsV) linked
    fixed.room frame last (by omega) few (old ▸ at_ (v := (36#64, 4, C.version))
      (by simp [ExecuteCall.copying, ExecuteCall.cells]))
    (at_ (v := (16#64, 8, out)) (by simp [ExecuteCall.copying]))
    (at_ (v := (40#64, 8, _)) List.mem_cons_self)
  have h1 := ExecuteStage.of_copy fixed few block some count h
  rw [← keep] at h1
  have linked := world.linked.work fixed.ses h1.state.work
  have cells1 : ∀ v ∈ C.cells, v ∈ C.testing (out + word (24 * rows.length)) :=
    fun v mem => List.mem_cons_of_mem _ mem
  have topT := (regs 4 (by decide) (by decide)).trans top
  have frameT := (regs 5 (by decide) (by decide)).trans frame
  have scriptT := (regs 14 (by decide) (by decide)).trans r14
  have dfT := path.direction.trans df
  refine .code path ?_
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := t
  dsimp only at *
  subst pcT tlsT
  obtain ⟨-, w, path, pcW, tlsW, regs, same'⟩ := lengths (r := rV) (f := fV) (fs := fsW)
    (left := rows.length - 1) (i := 0) linked fixed.room frameT
    (r13.trans (BitVec.add_zero _).symm) (count.symm ▸ few)
    (count.symm ▸ h1.state.cells (40#64, 8, _) List.mem_cons_self) (fun i lt => h1.now fixed lt)
    (by omega)
  have dfW := path.direction.trans dfT
  have topW := (regs 4 (by decide) (by decide)).trans topT
  have frameW := (regs 5 (by decide) (by decide)).trans frameT
  have h2 : ExecuteStage H S base start C mine (k + cost) mV C.cells out rows.length done :=
    { h1 with state := h1.state.forget cells1 }
  refine .code path ?_
  by_cases short : ∀ row ∈ done, row.bytes.length ≤ 520
  · exact runs_items world runs old (same'.symm ▸ h2) items' short (pcW.trans (by
      rw [List.drop_zero, ite_eq_left short])) tlsW dfW topW frameW
      ((regs 14 (by decide) (by decide)).trans scriptT) next
  · rw [List.drop_zero, ite_eq_right short] at pcW
    have long : itemsRule items result = .error (.script .pushSize) := by
      refine ite_eq_left (List.any_eq_true.mpr ?_)
      push Not at short
      obtain ⟨row, mem, gt⟩ := short
      refine ⟨row.bytes, ?_, by simpa using gt⟩
      rw [← items', stackItems, List.mem_reverse]
      exact List.mem_map_of_mem mem
    rw [long] at next
    have own := fixed.ses.writable h2.state.work (r := (C.err, 4))
      ⟨S, List.mem_cons_self, fixed.inside _ (by simp [ExecuteCall.rest])⟩ (by simp)
    have last := h2.stack.last
    rw [BitVec.add_assoc, show (64#64 : Word) + 8#64 = 72#64 by decide] at last
    obtain ⟨pcX, rX, fX, mX, fsX⟩ := w
    dsimp only at *
    subst pcW tlsW same'
    obtain ⟨-, x, path, pcX, tlsX, r12, r14, regs, same'⟩ := checkFailed (r := rX) (f := fX)
      (fs := fsX) linked fixed.room frameW (h2.state.cells (24#64, 8, C.err)
        (by simp [ExecuteCall.cells])) world.errSome own h2.stack.first last
    exact .code path (executeFail world ((h2.stored fixed same')) pcX tlsX
      (path.direction.trans dfW) ((regs 4 (by decide) (by decide) (by decide)).trans topW)
      ((regs 5 (by decide) (by decide) (by decide)).trans frameW) r12 r14
      (same' ▸ status_read (by decide)) fun v done => next v { done with
        work := done.work.fewer })

/-- The registers and arguments are stored. -/
theorem executeStarts (world : ExecuteSetting p H lib S base u.mem fs C)
    (entry : ExecuteEntry p H S base fs C src rows mine k u) :
    ∃ t, CheckedTrace p u t ∧ t.pc = executeEntry + 70 ∧ t.fsBase = fs ∧ t.regs 4 = C.sp ∧
      t.regs 5 = C.sp + 144#64 ∧ t.regs 14 = C.script ∧ t.regs 7 = src ∧
      t.regs 6 = word rows.length ∧ t.regs 16 = 0 ∧ t.regs 17 = 0 ∧
      FrameState H S base u.mem executeShape C.sp C.rest mine k t.mem C.cells [] := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses entry.work
  have canary := (fixed.ses.canary entry.work).trans world.guard
  have saved := calleeSaved_all.mp entry.saved
  have state : FrameState H S base u.mem executeShape C.sp C.rest mine k u.mem [] [] :=
    .begin (by simp [Cells]) entry.work
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  obtain ⟨pc, top, tls, df, -, link, a7, a6, a2, a1, a8, a9, execArg, errArg, work⟩ := entry
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r14, r7, r6, r16, r17, keep, cells⟩ := executeSave
    (f := f) (fs := fsV) linked fixed.room top fixed.ses.tls
    ((fixed.ses.away.mono fixed.frame.inside).reads) canary link execArg errArg
  simp only [savedCells, a1, a8, a9, saved] at cells
  exact ⟨t, path, pcT, tlsT, topT, frameT, r14.trans a2, r7.trans a7, r6.trans a6, r16, r17,
    state.changes (rs := []) (os := [(0#64, 152)]) fixed keep (by simp) (by decide) cells⟩

/-- ExecuteWitnessScript has the result of the reference rule. -/
theorem executeScript (world : ExecuteSetting p H lib S base u.mem fs C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base fs C.flags C.checker C.version C.code items cost result)
    (old : C.version = 1)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (entry : ExecuteEntry p H S base fs C src rows mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ExecuteDone p H S base u.mem fs C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have few : rows.length ≤ 8000512 := input.few.trans (by decide)
  obtain ⟨t, path, pc, tls, top, frame, script, a7, a6, zero, zero', state⟩ :=
    executeStarts world entry
  have df := path.direction.trans entry.direction
  have linked := world.linked.work fixed.ses state.work
  refine .code path ?_
  generalize u.mem = start at *
  obtain ⟨pcU, r, f, m, fsV⟩ := t
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, rest⟩ := executeOuter (f := f) (fs := fsV) linked fixed.room top frame a7 a6
    zero zero' few (state.cells (36#64, 4, C.version) (by simp [ExecuteCall.cells])) (.inl old)
  rw [old] at rest
  have dfT := path.direction.trans df
  have gap : ∀ o ∈ openSlots, ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
    simp only [openSlots, ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
    decide
  refine .code path ?_
  by_cases none : rows = []
  · subst none
    simp only [List.length_nil, ↓reduceIte] at rest
    obtain ⟨pcT, tlsT, topT, frameT, r14, keep, cells⟩ := rest
    have s1 := state.store (rs := []) (os := openSlots) fixed keep (by simp) (by decide) gap
      cells_clear.fits
    simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true] at cells
    have stage : ExecuteStage H S base start C mine (k + cost) t.mem C.cells 0 0 [] :=
      ⟨s1.fewer, cells.1, by rw [BitVec.add_assoc]; exact cells.2.1,
        by rw [BitVec.add_assoc]; exact cells.2.2.1, le_rfl, by omega, by simp,
        fun i lt => absurd lt (Nat.not_lt_zero _)⟩
    exact runs_items world runs old stage same (by simp) pcT tlsT dfT topT frameT (r14.trans script)
      next
  · have pos := List.length_pos_iff.mpr none
    simp only [show rows.length ≠ 0 by omega, ↓reduceIte] at rest
    obtain ⟨g, heap, call, keep, r7, g3, g5, g12, g14, g15⟩ := rest
    have s1 := (state.store (rs := []) (os := openSlots) fixed keep (by simp) (by decide) gap
      cells_clear.fits).call fixed cells_clear call
    rw [stackUnits, ← Nat.add_assoc] at s1
    refine s1.createLarge fixed cells_clear call dfT (by decide) r7 (by omega)
      (by unfold largeLimit; omega)
      fun v site some keep s2 => ?_
    have linked := world.linked.work fixed.ses s2.work
    have kept := calleeSaved_all.mp site.kept
    have dfV := site.direction
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, -, tlsV, -⟩ := site
    dsimp only at *
    subst pcE tlsV
    obtain ⟨-, w, path, pcW, tlsW, regs, keep, cells⟩ := executeOpen (f := fV) (fs := fsW) linked
      fixed.room (kept.2.1.trans g5) (kept.1.trans g3) (kept.2.2.1.trans g12)
      (kept.2.2.2.2.2.trans g15) (show rows.length ≠ 0 by omega) few
    have at_ (j : Nat) (other : j ≠ 12) := regs j other
    have below : ∀ o ∈ [((16#64 : Word), 8), (40#64, 8), (64#64, 8), (80#64, 8)],
        ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
      simp only [ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide
    have s3 := s2.store (rs := []) (os := [(16#64, 8), (40#64, 8), (64#64, 8), (80#64, 8)]) fixed
      keep (by simp) (by decide) below cells_clear.fits
    have base_ : (nextHeader (rV 0) []).1 = rV 0 := BitVec.add_zero _
    have zero (a : Word) : a + word (24 * ([] : List StackRow).length) = a := BitVec.add_zero _
    have copy : ExecuteCopy H S base start C mine (k + cost + rowUnits rows) w.mem
        (rV 0)
        (nextHeader (rV 0) []).1 rows [] [] := by
      rw [base_]
      refine ⟨{ s3 with cells := ?_ }, fun i lt => absurd lt (Nat.not_lt_zero _), rfl⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true] at cells
      exact List.forall_mem_cons.mpr ⟨cells.2.1, List.forall_mem_cons.mpr ⟨cells.1,
        List.forall_mem_cons.mpr ⟨cells.2.2.1, List.forall_mem_cons.mpr ⟨cells.2.2.2, s3.cells⟩⟩⟩⟩
    refine .code path (copyRows (done := []) fixed world.linked input (by simp) pos copy ⟨pcW, tlsW,
      path.direction.trans dfV, (at_ 4 (by decide)).trans topV,
      (at_ 5 (by decide)).trans (kept.2.1.trans g5),
      ((at_ 3 (by decide)).trans (kept.1.trans g3)).trans (zero src).symm,
      (at_ 14 (by decide)).trans ((kept.2.2.2.2.1.trans g14).trans script),
      (at_ 15 (by decide)).trans (kept.2.2.2.2.2.trans g15)⟩ fun x copies last site count h => ?_)
    exact tests_items world runs old none count few some h same last site next

end BtcLean.Impl.ISA.X86.Witness
