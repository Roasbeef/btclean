import BtcLean.Impl.ISA.RV64.CoreExecuteRun
import BtcLean.Impl.ISA.RV64.CoreTapscriptExits

/-!
  # ExecuteWitnessScript on RV64 for tapscripts

  The proof runs the function for signature version 3 from its first
  instruction to its return. The items are copied as for version 0. Then
  the script is scanned for OP_SUCCESS, the number of items is limited to
  1000, and the items are measured. The run from the call of EvalScript is
  a premise, so the result holds for every tapscript for which that run is
  known.

  Checked claims:
  * The return value and the status are those of the tapscript rule, when
    the policy flag that discourages OP_SUCCESS is off.
  * All blocks of the function go back to the storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (tapRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError)
open CoreEval (Regs)
open CoreScriptHash (VerifySite headRegs)
open CoreSpend hiding Linked
open CoreWitness
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out src : Word} {C : ExecuteCall} {mine : List (Word × Nat)}
  {k cost : Nat} {rows done : List StackRow} {items : List (List UInt8)}
  {result : Except ScriptError (List (List UInt8))} {u : State} {post : State → Prop}

/-- After the copy a tapscript goes to the scan. -/
private theorem tapTests (world : ExecuteSetting p H lib S base start C.narrow)
    (tap : TapLinked p H S base) (version : C.version = 3#64)
    (policy : C.flags &&& 524288#64 = 0)
    (runs : EvalNarrow p H lib S base start C items cost result)
    (some : rows ≠ []) (count : done.length = rows.length) (few : rows.length ≤ 4000000)
    (block : out ≠ 0) (even : out.toNat % 8 = 0)
    (h : ExecuteCopy H S base start C.narrow mine (k + cost) u.mem out rows done [])
    (same : stackItems rows = items)
    (site : VerifySite (C.narrow.turn src out rows.length rows.length) (executeEntry + 222) u)
    (next : ∀ v, ExecuteDone p H S base start C mine k
      (spendValue (tapRule C.code items result)) (spendStatus (tapRule C.code items result)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have items' := (copy_items count h).trans same
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  obtain ⟨t, path, pcT, regs, keep⟩ := tapStart linked fixed.room hold version
  have h1 := ExecuteStage.of_copy fixed few block even some count h
  rw [← keep] at h1
  exact .code path (scanExits world tap policy runs h1 items' ⟨pcT, regs⟩ next)

/-- ExecuteWitnessScript for a tapscript has the result of the tapscript rule. -/
theorem tapScript (world : ExecuteSetting p H lib S base u.mem C) (tap : TapLinked p H S base)
    (version : C.version = 3#64) (policy : C.flags &&& 524288#64 = 0)
    (gap : Apart (C.exec, C.execSize) (C.err, 4))
    (runs : EvalFrom p H lib S base u.mem C items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (entry : ExecuteEntry p H S base C src rows mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ExecuteDone p H S base u.mem C mine k
      (spendValue (tapRule C.code items result)) (spendStatus (tapRule C.code items result)) v →
      Served p lib post v) :
    Served p lib post u := by
  have own : H.Owned u.mem C.exec C.execSize := entry.work.owned (r := (C.exec, C.execSize))
    ⟨S, List.mem_cons_self, world.fixed.inside (C.exec, C.execSize) (by simp [ExecuteCall.rest])⟩
  have runs : EvalNarrow p H lib S base u.mem C items cost result := runs.narrow world own gap
  have world := world.narrow version
  have entry := entry.narrow
  have fixed := world.fixed
  have few := input.few
  have linked := world.linked.work fixed.ses entry.work
  have seen := fixed.frame.seen fixed.ses entry.work
  rw [world.guard] at seen
  have state : FrameState H S base u.mem executeShape C.sp C.narrow.rest mine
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
    rw [ite_eq_left (show C.narrow.version = 3#64 from version)] at pcT
    have stage : ExecuteStage H S base start C.narrow mine (k + cost) t.mem C.cells 0 0 [] := by
      refine ⟨(s1.fewer (k := k + cost)).forget fun v mem => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)), ⟨cells (32#64, 8, 0) (by simp), ?_,
        ?_, le_rfl, by omega, by simp, fun i lt => absurd lt (Nat.not_lt_zero _)⟩, by decide⟩
      · rw [BitVec.add_assoc]
        exact cells (40#64, 8, 0) (by simp)
      · rw [BitVec.add_assoc]
        exact cells (48#64, 8, 0) (by simp)
    exact scanExits world tap policy runs stage same ⟨pcT, regs⟩ next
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
    have copy : ExecuteCopy H S base start C.narrow mine (k + cost + rowUnits rows) w.mem (rV 10)
        rows [] [] := by
      refine ⟨{ s3 with cells := ?_ }, fun i lt => absurd lt (Nat.not_lt_zero _), rfl⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true] at cells
      exact List.forall_mem_cons.mpr ⟨cells.1, List.forall_mem_cons.mpr ⟨cells.2, s3.cells⟩⟩
    refine .code path (copyRows (done := []) fixed world.linked input newEven (by simp) pos copy
      ⟨pcW, by rw [ExecuteCall.turn, zero, zero]; exact regs⟩ fun x copies site count h => ?_)
    exact tapTests world tap version policy runs none count few some newEven h same site next

end BtcLean.Impl.ISA.RV64.CoreTapscript
