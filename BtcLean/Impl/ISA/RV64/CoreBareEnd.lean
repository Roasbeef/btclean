import BtcLean.Impl.ISA.RV64.CoreBareCode
import BtcLean.Impl.ISA.RV64.CoreScriptHashHash
import BtcLean.Impl.ISA.RV64.CoreScriptHashLeave

/-!
  # The end of VerifyScript for bare scripts on RV64

  The locking script has left a true top element and is not a script hash, or
  the P2SH flag is off.

  Checked claims:
  * The verdict is true, except that with the witness flag the verdict is
    false if the caller gave a witness.
  * Without both flags the verdict is true for every locking script.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State storeLE)
open BtcLean.Impl.ISA.Core
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow} {u : State}
  {post : State → Prop}

/-- The return needs only variables that are still there after the tests. -/
private theorem testLeave : ∀ v ∈ R.cells, v ∈ testCells R := fun v mem => by
  simp [testCells, mem]

/-- From the two tests to the return. -/
theorem afterBare (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' [])
    (site : VerifySite R.tested (verifyEntry + 646) u)
    (none : witnessFlag R.flags ≠ 0 → Script.witnessProgram? R.lockCode = none)
    (bare : Script.isPayToScriptHash R.lockCode = false) (clean : R.flags &&& 256#64 = 0)
    (accept : witnessFlag R.flags = 0 ∨ R.items = [] → ∀ v,
      VerifyDone p H S base start R mine k 1 0 v → Served p lib post v)
    (reject : witnessFlag R.flags ≠ 0 → R.items ≠ [] → ∀ v,
      VerifyDone p H S base start R mine k 0 42 v → Served p lib post v) :
    Served p lib post u := by
  refine afterProgram fixed h site none fun v site h => ?_
  refine askHash fixed h testAbove testFree site fun w site value h => ?_
  rw [bare] at value
  obtain ⟨pcU, r, m⟩ := w
  obtain rfl : pcU = verifyEntry + 888 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := bareReturn (fixed.linked.work fixed.ses h.work) hold
    value clean
  refine .code path ?_
  rw [← same] at h
  by_cases off : witnessFlag R.flags = 0
  · rw [ite_eq_left off] at pc
    exact leaveTrue fixed h testLeave (by simp [testCells]) testAbove ⟨pc, regs⟩
      (accept (.inl off))
  · rw [ite_eq_right off] at pc
    exact leaveTested fixed h testLeave (by simp [testCells]) (by simp [testCells]) testAbove
      ⟨pc, regs⟩ (fun empty => accept (.inr empty)) (reject off)

/-- The variables if there is no copy of the stack. -/
def plainCells (R : VerifyCall) : List (Word × Nat × Word) := (8#64, 8, 0) :: R.cells

/-- They have the slots of the main variables. -/
theorem plain_slots : cellSlots (plainCells R) = cellSlots (mainCells R) := rfl

/-- The variables at the exit. -/
private abbrev lastCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (104#64, 8, 0) :: plainCells R

/-- Their slots. -/
private theorem last_slots : cellSlots (lastCells R) = (104#64, 8) :: (8#64, 8) ::
    cellSlots R.cells := rfl

/-- They lie above the scratch space. -/
private theorem lastAbove : Above (lastCells R) := by
  unfold Above
  rw [last_slots, cells_slots]
  decide

/-- Without both flags the function returns true. -/
theorem afterPlain (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (plainCells R) out cap rows out' cap' rows' [])
    (site : VerifySite R.tested (verifyEntry + 646) u) (old : witnessFlag R.flags = 0)
    (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 646 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pcT, regsT, keep, cells⟩ := testStart (fixed.linked.work fixed.ses h.work) room
    hold
  have h1 := h.changes (news := lastCells R) fixed keep (by decide) (by decide)
    (List.forall_mem_cons.mpr ⟨cells _ (List.mem_singleton_self _), h.cells.changes keep
      (spots_apart (by
        have slots : cellSlots (plainCells R) = (8#64, 8) :: cellSlots R.cells := rfl
        rw [slots, cells_slots]
        decide))⟩)
  refine .code path ?_
  obtain ⟨pcV, g, m1⟩ := t
  dsimp only at *
  rw [ite_eq_left old] at pcT
  subst pcT
  obtain ⟨w, path, pcW, regsW, same⟩ := plainTest (fixed.linked.work fixed.ses h1.work) room
    regsT (h1.cells (8#64, 8, 0) (by simp [plainCells])) clean
  exact .code path (leaveTrue fixed (same.symm ▸ h1) (fun v mem => by simp [plainCells, mem])
    List.mem_cons_self lastAbove ⟨pcW, regsW⟩ next)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
