import BtcLean.Impl.ISA.RV64.CoreExecuteLengths
import BtcLean.Impl.ISA.RV64.CoreTapscriptFrom
import BtcLean.Impl.ISA.RV64.CoreTapscriptScan
import BtcLean.Impl.ISA.Spend.LeafScriptRule

/-!
  # From the OP_SUCCESS scan to the return of RV64 ExecuteWitnessScript

  The scan starts at offset 358 with the copied stack in place. A found
  OP_SUCCESS and a truncated push go straight to the release of the stack.
  A script that parses goes on to the limit of 1000 items, to the length
  test of the items and to EvalScript.

  Checked claims:
  * Every end of the scan returns the verdict of the tapscript rule.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (badOpcode_status itemsRule leftRule stackSize_status tapRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError OpSuccessScan)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open CoreWitness

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out : Word} {C : ExecuteCall} {mine : List (Word × Nat)}
  {k cap cost : Nat} {rows : List StackRow} {items : List (List UInt8)}
  {result : Except ScriptError (List (List UInt8))} {u : State} {post : State → Prop}

/-- Long items fail before EvalScript, and short ones go to it. -/
theorem fromLengths (world : ExecuteSetting p H lib S base start C.narrow)
    (runs : EvalNarrow p H lib S base start C items cost result)
    (h : ExecuteStage H S base start C.narrow mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items) (few : rows.length ≤ 1000) (some : rows ≠ [])
    (site : VerifySite (C.measuring out out (out + word (24 * rows.length))) (executeEntry + 250) u)
    (next : ∀ v, ExecuteDone p H S base start C mine k (spendValue (itemsRule items result))
      (spendStatus (itemsRule items result)) v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have pos := List.length_pos_iff.mpr some
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨⟨pcW, rW, mW⟩, path, pcE, regs, same'⟩ := lengths (left := rows.length - 1) (i := 0)
    (rows := rows) linked (by
      rw [show out + word (24 * 0) = out from BitVec.add_zero _]
      exact hold) (by omega) (fun i lt => h.now fixed lt) (by omega)
  dsimp only at *
  subst same'
  refine .code path ?_
  by_cases short : ∀ row ∈ rows, row.bytes.length ≤ 520
  · have rule : itemsRule items result = leftRule result := by
      refine ite_eq_right fun long => ?_
      obtain ⟨item, mem, gt⟩ := List.any_eq_true.mp long
      rw [← same, stackItems, List.mem_reverse, List.mem_map] at mem
      obtain ⟨row, mem, rfl⟩ := mem
      exact absurd (short row mem) (by simpa using gt)
    rw [rule] at next
    exact runs h same few short ⟨pcE.trans (by rw [List.drop_zero, ite_eq_left short]),
      headRegs regs⟩ next
  · rw [List.drop_zero, ite_eq_right short] at pcE
    subst pcE
    have long : itemsRule items result = .error (.script .pushSize) := by
      refine ite_eq_left (List.any_eq_true.mpr ?_)
      push Not at short
      obtain ⟨row, mem, gt⟩ := short
      refine ⟨row.bytes, ?_, by simpa using gt⟩
      rw [← same, stackItems, List.mem_reverse]
      exact List.mem_map_of_mem mem
    rw [long] at next
    obtain ⟨x, path, pcX, regs, same'⟩ := checkFailed linked regs world.errSome world.errWrite
    exact .code path (executeRelease world ⟨by rw [ite_eq_right some]; exact pcX, regs⟩
      (h.stored fixed same') (same' ▸ status_read (by decide)) fun v done => next v
        (ExecuteDone.widen (C := C) { done with work := done.work.fewer }))

/-- From the start of the scan at offset 358 to the return. -/
theorem scanExits (world : ExecuteSetting p H lib S base start C.narrow)
    (tap : TapLinked p H S base) (policy : C.flags &&& 524288#64 = 0)
    (runs : EvalNarrow p H lib S base start C items cost result)
    (h : ExecuteStage H S base start C.narrow mine (k + cost) u.mem C.cells out cap rows)
    (same : stackItems rows = items) (site : VerifySite C.main (executeEntry + 358) u)
    (next : ∀ v, ExecuteDone p H S base start C mine k
      (spendValue (tapRule C.code items result)) (spendStatus (tapRule C.code items result)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  obtain ⟨v, path, h1, stop⟩ := scanRun world tap policy h site
  refine .code path ?_
  unfold tapRule at next
  simp only [ExecuteCall.narrow_code, ExecuteCall.narrow_err] at stop
  generalize OpSuccessScan.scan C.code = s at stop next
  cases s with
  | found =>
    exact executeRelease world stop.1 h1 stop.2 fun v done => next v
      (ExecuteDone.widen (C := C) { done with work := done.work.fewer })
  | malformed =>
    exact executeRelease world stop.1 h1 (stop.2.trans badOpcode_status.symm) fun v done => next v
      (ExecuteDone.widen (C := C) { done with work := done.work.fewer })
  | exhausted =>
    have linked := world.linked.work fixed.ses h1.state.work
    have few : rows.length ≤ 8000512 := h1.stack.fits.trans h1.stack.small
    have count : items.length = rows.length := by rw [← same, stackItems_length]
    have last := h1.stack.last
    rw [BitVec.add_assoc] at last
    obtain ⟨pcV, r, m⟩ := v
    obtain ⟨pc, hold⟩ := stop
    dsimp only at *
    subst pc
    obtain ⟨w, path, rest⟩ := scanSize linked fixed.room hold few h1.stack.first last world.errSome
      world.errWrite
    refine .code path ?_
    by_cases big : 1000 < rows.length
    · rw [ite_eq_left big] at rest
      obtain ⟨pcW, regs, memW⟩ := rest
      rw [ite_eq_left (show 1000 < items.length by omega)] at next
      have some : rows ≠ [] := fun none => by simp [none] at big
      exact executeRelease world ⟨by rw [ite_eq_right some]; exact pcW, regs⟩
        (h1.stored fixed memW) (memW ▸ (status_read (by decide)).trans stackSize_status.symm)
        fun v done => next v (ExecuteDone.widen (C := C) { done with work := done.work.fewer })
    · rw [ite_eq_right big] at rest
      obtain ⟨memW, rest⟩ := rest
      rw [ite_eq_right (show ¬1000 < items.length by omega)] at next
      rw [← memW] at h1
      by_cases none : rows = []
      · subst none
        have rule : itemsRule items result = leftRule result := by
          rw [← same]
          rfl
        rw [rule] at next
        exact runs h1 same (by simp) (by simp) ⟨rest.1, rest.2⟩ next
      · rw [ite_eq_right (by simpa using none)] at rest
        exact fromLengths world runs h1 same (by omega) none ⟨rest.1, rest.2⟩ next

end BtcLean.Impl.ISA.RV64.CoreTapscript
