import BtcLean.Impl.ISA.X86.CoreTapscriptExits
import BtcLean.Impl.ISA.X86.CoreTapscriptStartCode
import BtcLean.Impl.ISA.X86.WitnessScriptRun

/-!
  # ExecuteWitnessScript on x86-64 for tapscripts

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

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Impl.ISA.X86.Witness
open BtcLean.Script (ScriptError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out src : Word} {C : ExecuteCall} {mine : List (Word × Nat)}
  {k cost : Nat} {rows done : List StackRow} {items : List (List UInt8)}
  {result : Except ScriptError (List (List UInt8))} {u : State} {post : State → Prop}

/-- After the copy a tapscript goes to the scan. -/
private theorem tapTests (world : ExecuteSetting p H lib S base start fs C.narrow)
    (tap : TapLinked p base) (version : C.version = 3) (policy : C.flags &&& 524288#64 = 0)
    (runs : EvalNarrow p H lib S base start fs C items cost result)
    (some : rows ≠ []) (count : done.length = rows.length) (few : rows.length ≤ 8000512)
    (block : out ≠ 0)
    (h : ExecuteCopy H S base start C.narrow mine (k + cost) u.mem out
      (out + word (24 * rows.length)) rows done [])
    (same : stackItems rows = items) (last : u.regs 0 = out + word (24 * rows.length))
    (site : RowSite C.narrow fs (src + word (24 * rows.length)) (src + word (24 * rows.length))
      (executeEntry + 320) u)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k
      (spendValue (tapRule C.code items result)) (spendStatus (tapRule C.code items result)) v →
      Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have items' := (copy_items count h).trans same
  have at_ {v : Word × Nat × Word} (mem : v ∈ C.copying out (out + word (24 * rows.length))
      rows.length) := h.state.cells v mem
  obtain ⟨t, path, pcT, tlsT, regsT, memT⟩ := arriveAt site.pc (tapStart (f := u.flags)
    (fs := u.fsBase) linked fixed.room site.frame (version ▸ at_ (v := (36#64, 4, C.version))
      (by simp [ExecuteCall.copying, ExecuteCall.cells])))
  rw [last] at memT
  have h1 := ExecuteStage.of_copy fixed few block some count h
  rw [← memT] at h1
  have first : readLE t.mem (C.sp + 16#64) 8 = out := by
    rw [memT]
    refine Eq.trans ?_ (at_ (v := (16#64, 8, out)) (by simp [ExecuteCall.copying]))
    exact storeLE_changes.read (Clear.apart (r := (C.sp + 16#64, 8)) fun r mem =>
      spots_apart (sp := C.sp) (os := [(72#64, 8)]) (zs := [(16#64, 8)]) (by decide) r
        (by simpa [spots] using mem) _ List.mem_cons_self)
  have stop : readLE t.mem (C.sp + 40#64) 8 = out + word (24 * done.length) := by
    rw [count]
    exact h1.state.cells (40#64, 8, _) List.mem_cons_self
  have h2 : ExecuteStage H S base start C.narrow mine (k + cost) t.mem C.cells out rows.length
      done :=
    { h1 with state := h1.state.forget fun v mem => List.mem_cons_of_mem _ mem }
  refine .code path (scanExits world tap policy runs h2 items' first stop pcT
    (tlsT.trans site.tls) (path.direction.trans site.direction) (by rw [regsT]; exact site.top)
    (by rw [regsT]; exact site.frame) (by rw [regsT]; exact site.script) next)

/-- ExecuteWitnessScript for a tapscript has the result of the tapscript rule. -/
theorem tapScript (world : ExecuteSetting p H lib S base u.mem fs C) (tap : TapLinked p base)
    (version : C.version = 3) (policy : C.flags &&& 524288#64 = 0)
    (gap : Apart (C.exec, C.execSize) (C.err, 4))
    (runs : EvalFrom p H lib S base u.mem fs C items cost result)
    (input : RowsInput H p.readable S base src rows) (same : stackItems rows = items)
    (entry : ExecuteEntry p H S base fs C src rows mine (k + cost + stackUnits rows) u)
    (next : ∀ v, ExecuteDone p H S base u.mem fs C mine k
      (spendValue (tapRule C.code items result)) (spendStatus (tapRule C.code items result)) v →
      Served p lib post v) :
    Served p lib post u := by
  have own : H.Owned u.mem C.exec C.execSize := entry.work.owned
    ⟨S, List.mem_cons_self, world.fixed.inside (C.exec, C.execSize) (by simp [ExecuteCall.rest])⟩
  have runs : EvalNarrow p H lib S base u.mem fs C items cost result :=
    runs.narrow world own gap
  have world := world.narrow (by rw [version]; rfl)
  have entry := entry.narrow
  have fixed := world.fixed
  have few : rows.length ≤ 8000512 := input.few.trans (by decide)
  obtain ⟨t, path, pc, tls, top, frame, script, a7, a6, zero, zero', state⟩ :=
    executeStarts world entry
  have df := path.direction.trans entry.direction
  have linked := world.linked.work fixed.ses state.work
  refine .code path ?_
  generalize u.mem = start at *
  obtain ⟨t, path, rest⟩ := arriveAt pc (executeOuter (f := t.flags) (fs := t.fsBase) linked
    fixed.room top frame a7 a6 zero zero' few
    (state.cells (36#64, 4, C.version) (by simp [ExecuteCall.cells])) (.inr version))
  rw [version] at rest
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
    have stage : ExecuteStage H S base start C.narrow mine (k + cost) t.mem C.cells 0 0 [] :=
      ⟨s1.fewer, cells.1, by rw [BitVec.add_assoc]; exact cells.2.1,
        by rw [BitVec.add_assoc]; exact cells.2.2.1, le_rfl, by omega, by simp,
        fun i lt => absurd lt (Nat.not_lt_zero _)⟩
    exact scanExits world tap policy runs stage same cells.2.2.2.1
      (cells.2.2.2.2.trans (BitVec.add_zero _).symm) pcT (tlsT.trans tls) dfT topT frameT
      (r14.trans script) next
  · have pos := List.length_pos_iff.mpr none
    simp only [show rows.length ≠ 0 by omega, ↓reduceIte] at rest
    rw [tls] at rest
    obtain ⟨g, heap, call, keep, r7, g3, g5, g12, g14, g15⟩ := rest
    have s1 := (state.store (rs := []) (os := openSlots) fixed keep (by simp) (by decide) gap
      cells_clear.fits).call fixed cells_clear call
    rw [stackUnits, ← Nat.add_assoc] at s1
    refine s1.createLarge fixed cells_clear call dfT (by decide) r7 (by omega)
      (by unfold largeLimit; omega)
      fun v site some keep s2 => ?_
    have linked := world.linked.work fixed.ses s2.work
    have kept := calleeSaved_all.mp site.kept
    obtain ⟨w, path, pcW, tlsW, regs, keep, cells⟩ := arriveAt site.pc (executeOpen
      (f := v.flags) (fs := v.fsBase) linked fixed.room (kept.2.1.trans g5) (kept.1.trans g3)
      (kept.2.2.1.trans g12) (kept.2.2.2.2.2.trans g15) (show rows.length ≠ 0 by omega) few)
    have at_ (j : Nat) (other : j ≠ 12) := regs j other
    have below : ∀ o ∈ [((16#64 : Word), 8), (40#64, 8), (64#64, 8), (80#64, 8)],
        ∀ z ∈ cellSlots C.cells, SlotsApart o z := by
      simp only [ExecuteCall.cells, cellSlots, List.map_cons, List.map_nil]
      decide
    have s3 := s2.store (rs := []) (os := [(16#64, 8), (40#64, 8), (64#64, 8), (80#64, 8)]) fixed
      keep (by simp) (by decide) below cells_clear.fits
    have base_ : (nextHeader (v.regs 0) []).1 = v.regs 0 := BitVec.add_zero _
    have zero (a : Word) : a + word (24 * ([] : List StackRow).length) = a := BitVec.add_zero _
    have copy : ExecuteCopy H S base start C.narrow mine (k + cost + rowUnits rows) w.mem
        (v.regs 0)
        (nextHeader (v.regs 0) []).1 rows [] [] := by
      rw [base_]
      refine ⟨{ s3 with cells := ?_ }, fun i lt => absurd lt (Nat.not_lt_zero _), rfl⟩
      simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true] at cells
      exact List.forall_mem_cons.mpr ⟨cells.2.1, List.forall_mem_cons.mpr ⟨cells.1,
        List.forall_mem_cons.mpr ⟨cells.2.2.1, List.forall_mem_cons.mpr ⟨cells.2.2.2, s3.cells⟩⟩⟩⟩
    refine .code path (copyRows (done := []) fixed world.linked input (by simp) pos copy ⟨pcW,
      tlsW.trans site.tls, path.direction.trans site.direction, (at_ 4 (by decide)).trans site.top,
      (at_ 5 (by decide)).trans (kept.2.1.trans g5),
      ((at_ 3 (by decide)).trans (kept.1.trans g3)).trans (zero src).symm,
      (at_ 14 (by decide)).trans ((kept.2.2.2.2.1.trans g14).trans script),
      (at_ 15 (by decide)).trans (kept.2.2.2.2.2.trans g15)⟩ fun x copies last site count h => ?_)
    exact tapTests world tap version policy runs none count few some h same last site next

end BtcLean.Impl.ISA.X86.CoreTapscript
