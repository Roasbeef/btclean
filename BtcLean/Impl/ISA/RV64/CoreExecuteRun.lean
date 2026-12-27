import BtcLean.Impl.ISA.RV64.CoreExecuteVerdict

/-!
  # ExecuteWitnessScript on RV64 agrees with the reference

  The proof runs the function for the ECDSA versions from its first
  instruction to its return. It uses only the result of EvalScript for the
  script and the items, so it holds for every kind of script for which this
  is known.

  Checked claims:
  * The return value and the status are those of the reference rule.
  * All blocks of the function go back to the storage.
  * One storage request is made for each item and one for all headers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (ItemsFit leftRule itemsRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError)
open CoreEval (Regs EvalRuns)
open CoreScriptHash (VerifySite keepRegs headRegs)
open CoreSpend hiding Linked
open StackBlock (spots)

/-- A call of ExecuteWitnessScript with the items `rows` at `src`. -/
structure ExecuteEntry (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (C : ExecuteCall) (src : Word) (rows : List StackRow) (mine : List (Word × Nat)) (k : Nat)
    (u : State) : Prop where
  /-- The program counter. -/
  pc : u.pc = executeEntry
  /-- The return address. -/
  link : u.regs 1 = C.back
  /-- The stack pointer. -/
  top : u.regs 2 = C.sp + 176#64
  /-- The caller's registers. -/
  saved : ∀ j ∈ CoreSha.saved, u.regs j = C.g j
  /-- The first argument is the start of the items. -/
  itemsArg : u.regs 10 = src
  /-- The second argument is their number. -/
  countArg : u.regs 11 = word rows.length
  /-- The third argument is the script. -/
  scriptArg : u.regs 12 = C.script
  /-- The fourth argument is the flag word. -/
  flagsArg : u.regs 13 = C.flags
  /-- The fifth argument is the signature version. -/
  versionArg : u.regs 14 = C.version
  /-- The sixth argument is the checker. -/
  checkerArg : u.regs 15 = C.checker
  /-- The seventh argument is the execution data. -/
  execArg : u.regs 16 = C.exec
  /-- The eighth argument is the status pointer. -/
  errArg : u.regs 17 = C.err
  /-- The storage. -/
  work : HeapWork H S base u.mem mine k

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out src : Word} {C : ExecuteCall}
  {mine : List (Word × Nat)} {k cap cost : Nat} {rows done : List StackRow}
  {items : List (List UInt8)} {u : State} {post : State → Prop}
  {result : Except ScriptError (List (List UInt8))}

/-- The version is not the one for tapscript. -/
private theorem notTapscript (old : C.version = 0 ∨ C.version = 1) : C.version ≠ 3#64 := by
  rcases old with old | old <;> rw [old] <;> decide

/-- The script runs on the new stack, and the function returns. -/
private theorem runs_items (world : ExecuteSetting p H lib S base start C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base C.cell C.flags C.checker C.version C.code items cost result)
    (old : C.version = 0 ∨ C.version = 1)
    (h : ExecuteStage H S base start C mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items) (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (site : VerifySite C.main (executeEntry + 494) u)
    (next : ∀ v, ExecuteDone p H S base start C mine k (spendValue (itemsRule items result))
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
  exact runItems world (runs fit) old h same short site fun v out cap rows site value code left
    short h => executeVerdict world h short site value code left next

/-- The lengths are tested. A long item ends the function. -/
private theorem tests_items (world : ExecuteSetting p H lib S base start C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base C.cell C.flags C.checker C.version C.code items cost result)
    (old : C.version = 0 ∨ C.version = 1)
    (some : rows ≠ []) (count : done.length = rows.length) (few : rows.length ≤ 4000000)
    (block : out ≠ 0) (even : out.toNat % 8 = 0)
    (h : ExecuteCopy H S base start C mine (k + cost) u.mem out rows done [])
    (same : stackItems rows = items)
    (site : VerifySite (C.turn src out rows.length rows.length) (executeEntry + 222) u)
    (next : ∀ v, ExecuteDone p H S base start C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have pos := List.length_pos_iff.mpr some
  have items' := (copy_items count h).trans same
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨⟨pcT, rT, mT⟩, path, pcE, regs, keep⟩ := checkStart linked fixed.room hold rfl
    (by omega) (few.trans (by decide))
    (h.state.cells (32#64, 8, out) (by simp [ExecuteCall.opened]))
    (notTapscript old)
  have h1 := ExecuteStage.of_copy fixed few block even some count h
  dsimp only at *
  rw [← keep] at h1
  subst pcE
  have linked := world.linked.work fixed.ses h1.state.work
  refine .code path ?_
  obtain ⟨⟨pcW, rW, mW⟩, path, pcE, regs, same'⟩ := lengths (left := rows.length - 1) (i := 0)
    (rows := done) linked (by
      rw [show out + word (24 * 0) = out from BitVec.add_zero _, count]
      exact regs) (count.symm ▸ few) (fun i lt => h1.now fixed lt) (by omega)
  dsimp only at *
  subst same'
  refine .code path ?_
  by_cases short : ∀ row ∈ done, row.bytes.length ≤ 520
  · exact runs_items world runs old h1 items' short ⟨pcE.trans (by
      rw [List.drop_zero, ite_eq_left short]), headRegs regs⟩ next
  · rw [List.drop_zero, ite_eq_right short] at pcE
    subst pcE
    have long : itemsRule items result = .error (.script .pushSize) := by
      refine ite_eq_left (List.any_eq_true.mpr ?_)
      push Not at short
      obtain ⟨row, mem, gt⟩ := short
      refine ⟨row.bytes, ?_, by simpa using gt⟩
      rw [← items', stackItems, List.mem_reverse]
      exact List.mem_map_of_mem mem
    rw [long] at next
    obtain ⟨x, path, pcX, regs, same'⟩ := checkFailed linked regs world.errSome world.errWrite
    have none : done ≠ [] := by
      rw [← List.length_pos_iff]
      omega
    exact .code path (executeRelease world ⟨by rw [ite_eq_right none]; exact pcX, regs⟩
      (h1.stored fixed same') (same' ▸ status_read (by decide)) fun v done => next v { done with
        work := done.work.fewer })

/-- ExecuteWitnessScript has the result of the reference rule. -/
theorem executeScript (world : ExecuteSetting p H lib S base u.mem C)
    (runs : ItemsFit items →
      EvalRuns p H lib S base C.cell C.flags C.checker C.version C.code items cost result)
    (old : C.version = 0 ∨ C.version = 1)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (entry : ExecuteEntry p H S base C src rows mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ExecuteDone p H S base u.mem C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have few := input.few
  have linked := world.linked.work fixed.ses entry.work
  have seen := fixed.frame.seen fixed.ses entry.work
  rw [world.guard] at seen
  have state : FrameState H S base u.mem executeShape C.sp C.rest mine
      (k + cost + stackUnits rows) u.mem [] [] := .begin (by simp [Cells]) entry.work
  obtain ⟨pcU, r, start⟩ := u
  obtain ⟨pc, link, top, saved, r10, r11, r12, r13, r14, r15, r16, r17, work⟩ := entry
  dsimp only at *
  subst pc
  obtain ⟨t, path, keep, cells, rest⟩ := executeEnter linked fixed.room top saved link seen r10 r11
    r12 r13 r14 r15 r16 r17 few
  have s1 := state.changes (rs := []) (os := enterSlots) fixed keep (by simp) (by decide) cells
  refine .code path ?_
  by_cases none : rows = []
  · subst none
    simp only [List.length_nil, ↓reduceIte] at rest
    obtain ⟨pcT, regs, r8⟩ := rest
    rw [ite_eq_right (notTapscript old)] at pcT
    have stage : ExecuteStage H S base start C mine (k + cost) t.mem C.cells 0 0 [] := by
      refine ⟨(s1.fewer (k := k + cost)).forget fun v mem => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)), ⟨cells (32#64, 8, 0) (by simp), ?_,
        ?_, le_rfl, by omega, by simp, fun i lt => absurd lt (Nat.not_lt_zero _)⟩, by decide⟩
      · rw [BitVec.add_assoc]
        exact cells (40#64, 8, 0) (by simp)
      · rw [BitVec.add_assoc]
        exact cells (48#64, 8, 0) (by simp)
    have linked := world.linked.work fixed.ses s1.work
    obtain ⟨pcV, rV, mV⟩ := t
    dsimp only at *
    subst pcT
    obtain ⟨w, path, pcW, regs, same'⟩ := checkEmpty linked fixed.room regs r8
      (cells (32#64, 8, 0) (by simp))
    exact .code path (runs_items world runs old (same'.symm ▸ stage) same (by simp) ⟨pcW, regs⟩
      next)
  · have pos := List.length_pos_iff.mpr none
    simp only [show rows.length ≠ 0 by omega, ↓reduceIte] at rest
    obtain ⟨pcT, link, r10, regs⟩ := rest
    rw [stackUnits, ← Nat.add_assoc] at s1
    refine s1.createLarge fixed open_clear ⟨pcT, rfl, link, (executeRegs (headRegs regs)).1,
      fun _ _ => rfl⟩ (by decide) r10 (by omega) (by unfold largeLimit; omega)
      fun v site some al keep s2 => ?_
    have linked := world.linked.work fixed.ses s2.work
    have regs := returnRegs regs site fun v mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact executeOwn v mem
      · clear * - mem
        revert v
        simp [CoreSha.saved]
    obtain ⟨pcV, rV, mV⟩ := v
    obtain ⟨pcE, -, -⟩ := site
    dsimp only at *
    subst pcE
    obtain ⟨w, path, pcW, regs, keep, cells⟩ := executeOpen linked fixed.room regs
      (show rows.length ≠ 0 by omega) few
    have newEven : (rV 10).toNat % 8 = 0 := by omega
    have s3 := (s2.forget (news := C.cells) fun v mem => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))).store (rs := [])
      (os := [(32#64, 8), (48#64, 8)]) fixed keep (by simp) (by decide) (by
        simp only [ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
        decide) execute_clear.fits
    have zero (a : Word) : a + word (24 * ([] : List StackRow).length) = a := BitVec.add_zero _
    have copy : ExecuteCopy H S base start C mine (k + cost + rowUnits rows) w.mem (rV 10)
        rows [] [] := by
      refine ⟨{ s3 with cells := ?_ }, fun i lt => absurd lt (Nat.not_lt_zero _), rfl⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true] at cells
      exact List.forall_mem_cons.mpr ⟨cells.1, List.forall_mem_cons.mpr ⟨cells.2, s3.cells⟩⟩
    refine .code path (copyRows (done := []) fixed world.linked input newEven (by simp) pos copy
      ⟨pcW, by rw [ExecuteCall.turn, zero, zero]; exact regs⟩ fun x copies site count h => ?_)
    exact tests_items world runs old none count few some newEven h same site next

end BtcLean.Impl.ISA.RV64.CoreWitness
