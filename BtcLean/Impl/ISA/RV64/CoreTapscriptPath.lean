import BtcLean.Impl.ISA.RV64.CoreProgramDigest
import BtcLean.Impl.ISA.RV64.CoreProgramRun
import BtcLean.Impl.ISA.RV64.CoreTapscriptCallCode
import BtcLean.Impl.ISA.RV64.CoreTapscriptCopy
import BtcLean.Impl.ISA.RV64.CoreTapscriptExecute
import BtcLean.Impl.ISA.RV64.CoreTapscriptWeightCode

/-!
  # RV64 VerifyWitnessProgram runs a tapscript

  Checked claims:
  * The copy of the tapscript moves into the script object, and the budget is
    the serialized size of the witness plus 50.
  * ExecuteWitnessScript gets signature version 3, the execution data and the
    items below the script. Its verdict is the result of the function.
  * The run from the call of EvalScript is a premise.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (tapRule witnessSize witness_lt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError witnessSerializedSize)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open CoreTapscript (EvalFrom TapLinked tapScript)
open CoreWitness
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n c cost : Nat} {rows : List StackRow} {script : StackRow}
  {u : State} {post : State → Prop} {annex : Option (List UInt8)}
  {result : Except ScriptError (List (List UInt8))}

/-- The variables after the move. The size of the script object has changed. -/
private def moveCells (C : ProgramCall) : List (Word × Nat × Word) :=
  (585#64, 1, 0) :: (626#64, 1, 0) :: (672#64, 1, 0) :: C.cells

/-- The variables fit in the frame. -/
private theorem move_fit : programShape.Fits (cellSlots (moveCells C)) := by
  simp only [moveCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The object slot avoids the variables. -/
private theorem move_apart : ∀ o ∈ [((152#64 : Word), 32)], ∀ z ∈ cellSlots (moveCells C),
    SlotsApart o z := by
  simp only [moveCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The budget avoids the constants of the call. -/
private theorem budget_apart : ∀ o ∈ budgetSlots, ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
  simp only [budgetSlots, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- Every callee keeps the registers from the copy to the call. -/
private theorem runningOwn : ∀ v ∈ C.running vec src c, v.1 ∈ CoreSha.saved ∨ v = (2, C.sp) :=
  fun v mem => fetchingOwn (a := 0) (l := 0) v (List.mem_append_left _ mem)

/-- The room for a copy of the whole witness holds the copies of the script and
of the items below it. -/
theorem Leaf.room {code : List UInt8}
    (h : Leaf p H S base start vec src C mine (k + (cost + stackUnits rows)) n annex code u)
    (scriptAt : rows[n]? = some script) :
    Leaf p H S base start vec src C mine
      (k + cost + stackUnits (rows.take n) + units script.bytes.length) n annex code u := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  obtain ⟨spare, eq⟩ := Nat.exists_eq_add_of_le (stackUnits_item lt)
  have same : k + (cost + stackUnits rows) =
      k + cost + stackUnits (rows.take n) + units rows[n].bytes.length + spare := by omega
  exact { h with frame := FrameState.fewer (same ▸ h.frame) }

/-- VerifyWitnessProgram runs the tapscript and returns the verdict of the
tapscript rule. -/
theorem tapscriptRun (world : ProgramSetting p H lib S base start C) (tap : TapLinked p H S base)
    (policy : C.flags &&& 524288#64 = 0) (witness : WitnessInput p H S base vec src rows)
    (scriptAt : rows[n]? = some script)
    (h : Leaf p H S base start vec src C mine
      (k + cost + stackUnits (rows.take n) + units script.bytes.length) n annex script.bytes u)
    (runs : ∀ (v : State) (data : Word),
      TapReady v.mem C.sp annex script.bytes (witnessSerializedSize (rows.map StackRow.bytes)) →
      EvalFrom p H lib S base v.mem (C.execute v.regs (programEntry + 1812) data script.bytes 3)
        (stackItems (rows.take n)) cost result)
    (next : ∀ v, ProgramDone p H S base start C mine k
      (spendValue (tapRule script.bytes (stackItems (rows.take n)) result))
      (spendStatus (tapRule script.bytes (stackItems (rows.take n)) result)) v →
      Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have input := witness.items
  have few := input.few
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  have len : (rows.take n).length = n := by
    rw [List.length_take]
    omega
  have short : ∀ row ∈ rows, row.bytes.length ≤ 4000000 := by
    intro row mem
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    exact (input.now h.frame.work lt).small
  have small := short _ (List.getElem_mem lt)
  refine tapCopy world input scriptAt h fun v q cap site temp data frame0 => ?_
  have linked := world.linked.work fixed.ses frame0.work
  have first := (frame0.work.read (witness.own.head 8 (by decide))
    (witness.away.heads le_rfl (by decide))).trans witness.first
  have last := (frame0.work.read (witness.own.field 8 8 (by decide))
    (witness.away.reads.field 8 8 (by norm_num))).trans witness.last
  have away := (witness.away.mono fixed.frame.inside).reads
  have inline : readLE v.mem (C.sp + 180#64) 4 = 0 := by
    have := (emptyScript (obj := C.sp + 152#64) (by
      rw [BitVec.add_assoc]
      exact frame0.cells (176#64, 8, 0) (by simp [leafCells]))).field
    rwa [BitVec.add_assoc] at this
  have gone {o : Word × Nat} (fit : programShape.Fits [o]) (some : 28 < cap) :
      Apart (C.sp + o.1, o.2) (q, rows[n].bytes.length) := by
    rcases temp.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact (frame0.away (fixed.stacked fit _ (by simp [spots])) (q, cap)
        (by simp [scriptBlocks_some some])).mono_right (.head block.fits)
  obtain ⟨pcU, r, m⟩ := v
  obtain ⟨pc, regs⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regsT, r14, r15, keep, done, taken, all⟩ := weightStart linked fixed.room
    regs inline witness.read witness.even away first last few
  have script1 := temp.taken taken all (keep.mono (by simp [spots]))
    (SlotsApart.spots (sp := C.sp) (r := (152#64, 32)) (s := (344#64, 32)) (by decide))
    fun some => ⟨gone (o := (152#64, 32)) (by decide) some,
      gone (o := (344#64, 32)) (by decide) some⟩
  have frame1 := (frame0.forget (news := moveCells C) fun v mem => by
      simp only [moveCells, leafCells, List.mem_cons] at mem ⊢
      tauto).store (rs := []) (os := [(152#64, 32)]) fixed keep (by simp) (by decide) move_apart
    move_fit
  rw [← scriptBlocks_moved (C.sp + 152#64)] at frame1
  have data1 := data.keep keep (slotClear (o := 552#64) (by decide))
  refine .code path ?_
  obtain ⟨pcU, r', m'⟩ := t
  dsimp only at *
  subst pcT
  have linkedT := world.linked.work fixed.ses frame1.work
  obtain ⟨w, path', pcW, regsW, sum, memW⟩ := weightRows (i := 0) (left := rows.length) linkedT
    regsT (by rw [r14]; simp [word]) few (fun i lt => input.now frame1.work lt) (by simp) r15
  refine .code path' ?_
  obtain ⟨pcU, r'', m''⟩ := w
  dsimp only at *
  subst pcW memW
  have checker : readLE m'' (C.sp + 8#64) 8 = C.checker :=
    frame1.cells (8#64, 8, C.checker) (by simp [moveCells, ProgramCall.cells])
  obtain ⟨x, path'', args, regsX, keepX, mark, budget⟩ := tapCall linkedT fixed.room regsW checker
  refine .code path'' ?_
  have script2 := scriptKept frame1 fixed script1 keepX (by decide) (by decide)
  have frame2 := (frame1.forget (news := C.cells) fun v mem => by
      simp only [moveCells, List.mem_cons] at mem ⊢
      tauto).store (rs := []) (os := budgetSlots) fixed keepX (by simp) (by decide) budget_apart
    program_clear.fits
  have ready : TapReady x.mem C.sp annex rows[n].bytes
      (witnessSerializedSize (rows.map StackRow.bytes)) := by
    refine ⟨data1.keep keepX (slotClear (o := 552#64) (by decide)),
      (slotWord keepX (by decide)).trans (frame1.cells (585#64, 1, 0) (by simp [moveCells])), mark,
      ?_, (slotWord keepX (by decide)).trans (frame1.cells (672#64, 1, 0) (by simp [moveCells])),
      witness_lt few short⟩
    rw [budget, sum, List.drop_zero, ← witnessSize few short]
  have gap : Apart (C.sp + 552#64, 121) (C.err, 4) :=
    (fixed.apart _ errRest).mono (programShape.slots (os := [(552#64, 121)]) (by decide) _
      (by simp [spots]))
  refine callAround (version := 3) (back := programEntry + 1812) world small (by decide) script2
    frame2 (len.symm ▸ args) regsX runningOwn (runningRegs regsX).1
    (fun world' entry next => tapScript world' tap rfl policy gap (runs x _ ready) (input.take n)
      rfl entry next)
    fun y site value code script3 frame3 => ?_
  obtain ⟨pcU, ry, my⟩ := y
  obtain ⟨pc, regsY⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨⟨pcZ, rz, mz⟩, pathZ, pcZ, same, memZ⟩ := tapBack (r := ry)
    (world.linked.work fixed.ses frame3.work)
  dsimp only at *
  subst same memZ
  exact .code pathZ (programReturn world pcZ (headRegs regsY) value script3 small frame3 code next)

end BtcLean.Impl.ISA.RV64.CoreTaproot
