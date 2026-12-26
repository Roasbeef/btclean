import BtcLean.Impl.ISA.X86.CoreTaprootCallCode
import BtcLean.Impl.ISA.X86.CoreTaprootMoveCode
import BtcLean.Impl.ISA.X86.CoreTapscriptCall
import BtcLean.Impl.ISA.X86.CoreTapscriptCopy
import BtcLean.Impl.ISA.X86.WitnessProgramDigest

/-!
  # The run of a tapscript in x86-64 VerifyWitnessProgram

  After the commitment holds, VerifyWitnessProgram copies the tapscript,
  moves it into the script object, starts the budget of the signature checks
  at the size of the witness plus 50 and calls ExecuteWitnessScript for
  signature version 3. The run of the tapscript from the call of EvalScript
  is a premise.

  Checked claims:
  * The function returns the verdict of the tapscript rule for the items
    below the script and the control block.
  * At the call the execution data has the leaf hash, the annex and the
    budget, and no code separator.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (witnessSize witness_lt)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.CoreTapscript (EvalFrom TapLinked runTapscript tapRule)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError witnessSerializedSize)
open StackBlock (spots)
open Witness

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs vec src : Word} {C : ProgramCall}
  {mine : List (Word × Nat)} {k n cost : Nat} {rows : List StackRow} {script : StackRow}
  {u : State} {post : State → Prop} {annex : Option (List UInt8)}
  {result : Except ScriptError (List (List UInt8))}

/-- The variables after the move. The size of the script object has changed. -/
def moveCells (C : ProgramCall) (n : Nat) : List (Word × Nat × Word) :=
  (561#64, 1, 0) :: (602#64, 1, 0) :: (648#64, 1, 0) :: (32#64, 8, word n) :: C.cells

/-- The variables fit in the frame. -/
private theorem move_fit : programShape.Fits (cellSlots (moveCells C n)) := by
  simp only [moveCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The object slot avoids the variables. -/
private theorem move_apart : ∀ o ∈ [((112#64 : Word), 32)], ∀ z ∈ cellSlots (moveCells C n),
    SlotsApart o z := by
  simp only [moveCells, ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- The slots of the call avoid the constants of the call. -/
private theorem call_apart : ∀ o ∈ [((18446744073709551592#64 : Word), 24), (602#64, 1),
    (608#64, 8)], ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
  simp only [ProgramCall.cells, cellSlots, List.map_cons, List.map_nil]
  decide

/-- Slots that miss the execution data. -/
private theorem execClear {os : List (Word × Nat)} (gap : ∀ o ∈ os, SlotsApart o (528#64, 74)) :
    Clear (spots C.sp os) (C.sp + 528#64) 74 :=
  Clear.apart (r := (C.sp + 528#64, 74)) fun r mem => by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact (gap o own).spots (s := (528#64, 74))

/-- The state at the call of ExecuteWitnessScript, as the run of the tapscript
sees it: the execution data with the budget `weight`, no code separator and
no hash of the signed output yet. The budget is small. -/
def TapReady (m : Memory) (sp : Word) (annex : Option (List UInt8)) (script : List UInt8)
    (weight : Nat) : Prop :=
  TapData m sp annex script ∧ readLE m (sp + 561#64) 1 = 0 ∧ readLE m (sp + 602#64) 1 = 1 ∧
    readLE m (sp + 608#64) 8 = word weight + 50#64 ∧ readLE m (sp + 648#64) 1 = 0 ∧
    weight < 2 ^ 62

/-- The room for a copy of the whole witness holds the copies of the script and
of the items below it. -/
theorem Leaf.room {code : List UInt8}
    (h : Leaf p H S base start fs vec src C mine (k + (cost + stackUnits rows)) (n + 2) annex
      code u) (scriptAt : rows[n]? = some script) :
    Leaf p H S base start fs vec src C mine
      (k + cost + stackUnits (rows.take n) + units script.bytes.length) (n + 2) annex code u := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp scriptAt
  obtain ⟨spare, eq⟩ := Nat.exists_eq_add_of_le (stackUnits_item lt)
  have same : k + (cost + stackUnits rows) =
      k + cost + stackUnits (rows.take n) + units rows[n].bytes.length + spare := by omega
  exact { h with frame := FrameState.fewer (same ▸ h.frame) }

/-- VerifyWitnessProgram runs the tapscript and returns the verdict of the
tapscript rule. -/
theorem tapscriptRun (world : ProgramSetting p H lib S base start fs C) (tap : TapLinked p base)
    (policy : C.flags &&& 524288#64 = 0) (witness : WitnessInput p H S base vec src rows)
    (scriptAt : rows[n]? = some script)
    (h : Leaf p H S base start fs vec src C mine
      (k + cost + stackUnits (rows.take n) + units script.bytes.length) (n + 2) annex
      script.bytes u)
    (runs : ∀ (v : State) (data : Word),
      TapReady v.mem C.sp annex script.bytes (witnessSerializedSize (rows.map StackRow.bytes)) →
      EvalFrom p H lib S base v.mem fs (C.execute v.regs (programEntry + 2718) data script.bytes 3)
        (stackItems (rows.take n)) cost result)
    (next : ∀ v, ProgramDone p H S base start fs C mine k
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
  refine tapCopy world input scriptAt h fun v q cap site r3 r13 r14 temp data frame0 => ?_
  have linked := world.linked.work fixed.ses frame0.work
  have inline := frame0.cells (140#64, 4, 0) (by simp [leafCells])
  have first := (frame0.work.read (witness.own.head 8 (by decide))
    (witness.away.heads le_rfl (by decide))).trans witness.first
  have last := (frame0.work.read (witness.own.field 8 8 (by decide))
    (witness.away.reads.field 8 8 (by norm_num))).trans witness.last
  have gone {o : Word × Nat} (fit : programShape.Fits [o]) (some : 28 < cap) :
      Apart (C.sp + o.1, o.2) (q, rows[n].bytes.length) := by
    rcases temp.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · omega
    · exact (FrameState.away frame0 (r := (C.sp + o.1, o.2))
        (fixed.stacked fit _ (List.mem_singleton_self _)) (q, cap)
        (by simp [scriptBlocks_some some])).mono_right (.head block.fits)
  obtain ⟨pc, tls, df, top, frame⟩ := site
  obtain ⟨pcU, r, f, m, fsV⟩ := v
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, r1, r7, r0, r10, kept, keep, done, taken, all⟩ := moveStart
    (f := f) (fs := fsV) linked fixed.room frame r3 inline witness.read first last few
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at kept
  obtain ⟨k3, k4, k5, k12, k13, k14, k15⟩ := kept
  have script1 := temp.taken taken all (keep.mono (by simp [spots]))
    (SlotsApart.spots (sp := C.sp) (r := (112#64, 32)) (s := (304#64, 32)) (by decide))
    fun some => ⟨gone (o := (112#64, 32)) (by decide) some,
      gone (o := (304#64, 32)) (by decide) some⟩
  have frame1 := (frame0.forget (news := moveCells C (n + 2)) fun v mem => by
      simp only [moveCells, leafCells, List.mem_cons] at mem ⊢
      tauto).store (rs := []) (os := [(112#64, 32)]) fixed keep (by simp) (by decide) move_apart
    move_fit
  rw [← scriptBlocks_moved (C.sp + 112#64)] at frame1
  have data1 := data.keep keep (execClear (by decide))
  refine .code path ?_
  obtain ⟨pcU, r', f', m', fsV'⟩ := t
  dsimp only at *
  subst pcT tlsT
  have linkedT := world.linked.work fixed.ses frame1.work
  obtain ⟨-, w, path', pcW, tlsW, memW, sum, regsW⟩ := weightRows (f := f') (fs := fsV')
    (i := 0) (left := rows.length) linkedT (by rw [r1]; simp [word]) r7 few
    (fun i lt => input.now frame1.work lt) (by simp) r0 r10
  refine .code path' ?_
  obtain ⟨pcU, r'', f'', m'', fsV''⟩ := w
  dsimp only at *
  subst pcW tlsW memW
  have reg (j : Nat) (out : j ∉ weightRegs) := regsW j out
  have cell (v : Word × Nat × Word) (mem : v ∈ moveCells C (n + 2)) := frame1.cells v mem
  obtain ⟨-, x, path'', pcX, tlsX, topX, keptX, r7X, r6X, r2X, r1X, r8X, r9X, keepX, cellsX⟩ :=
    tapCall (f := f'') (fs := fsV'') linkedT fixed.room
    ((reg 4 (by decide)).trans (k4.trans top)) ((reg 5 (by decide)).trans (k5.trans frame))
    (cell (32#64, 8, word (n + 2)) (by simp [moveCells]))
    (cell (40#64, 8, C.checker) (by simp [moveCells, ProgramCall.cells]))
    (cell (52#64, 4, C.flags) (by simp [moveCells, ProgramCall.cells]))
  refine .code path'' ?_
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cellsX
  obtain ⟨c24, c16, c8, c602, c608⟩ := cellsX
  have script2 := FrameState.keepScript frame1 fixed script1 keepX (by decide) (by decide)
  have frame2 := (frame1.forget (news := C.cells) fun v mem => by
      simp only [moveCells, List.mem_cons] at mem ⊢
      tauto).store (rs := []) (os := [(18446744073709551592#64, 24), (602#64, 1), (608#64, 8)])
    fixed keepX (by simp) (by decide) call_apart cells_fit
  have ready : TapReady x.mem C.sp annex rows[n].bytes
      (witnessSerializedSize (rows.map StackRow.bytes)) := by
    refine ⟨data1.keep keepX (execClear (by decide)), (slotWord keepX (by decide)).trans
      (cell (561#64, 1, 0) (by simp [moveCells])), c602, ?_⟩
    refine ⟨?_, (slotWord keepX (by decide)).trans (cell (648#64, 1, 0) (by simp [moveCells])),
      witness_lt few short⟩
    rw [c608, sum, List.drop_zero, ← witnessSize few short]
  have status := (reg 13 (by decide)).trans (k13.trans r13)
  refine runTapscript (back := programEntry + 2718) world tap policy
    (runs x (movedData (C.sp + 112#64) q cap) ready) (input.take n) rfl
    (short _ (List.getElem_mem lt)) (by decide) script2 frame2 pcX tlsX
    (path''.direction.trans (path'.direction.trans (path.direction.trans df)))
    topX (r7X.trans ((reg 14 (by decide)).trans (k14.trans r14)))
    (by rw [r6X, len, ← Counts.add n 2]; exact BitVec.add_sub_cancel ..) r2X r1X r8X r9X
    (by
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨c24, c16, c8.trans status⟩)
    fun y site value code script3 frame3 => ?_
  obtain ⟨pcY, topY, keptY, tlsY, dfY⟩ := site
  have k5Y := (calleeSaved_all.mp keptY).2.1
  obtain ⟨pcU, ry, fy, my, fsy⟩ := y
  dsimp only at *
  subst pcY tlsY
  obtain ⟨-, z, pathZ, rfl⟩ := tapBack (f := fy) (fs := fsy)
    (world.linked.work fixed.ses frame3.work)
  refine .code pathZ (programReturn world rfl rfl dfY topY ?_ value ?_ script3 frame3 code next)
  · exact k5Y.trans ((keptX 5 (by simp [calleeSaved])).trans
      ((reg 5 (by decide)).trans (k5.trans frame)))
  · cases tapRule rows[n].bytes (stackItems (rows.take n)) result <;> rfl

end BtcLean.Impl.ISA.X86.CoreTaproot
