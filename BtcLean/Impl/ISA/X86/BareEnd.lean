import BtcLean.Impl.ISA.X86.BareCode
import BtcLean.Impl.ISA.X86.ScriptHashHash

/-!
  # The end of VerifyScript for a bare locking script on x86-64

  Checked claims:
  * If the locking script is neither a witness program nor a script hash, the
    verdict is true after a true top element. With the witness flag it is
    false if the caller gave a witness.
  * Without both flags the verdict is true for every locking script.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out out' : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow} {u : State}
  {post : State → Prop}

/-- The variables that the last exits need. -/
private theorem test_late : ∀ v ∈ lateCells R, v ∈ testCells R := fun v mem => by
  rcases List.mem_cons.mp mem with rfl | mem
  · simp [testCells]
  · simp [testCells, VerifyCall.cells, mem]

/-- From the two tests to the return. -/
theorem afterBare (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' [])
    (site : RunSite fs R (verifyEntry + 950) u)
    (none : witnessFlag R.flags ≠ 0 → Script.witnessProgram? R.lockCode = none)
    (bare : Script.isPayToScriptHash R.lockCode = false) (clean : R.flags &&& 256#64 = 0)
    (accept : witnessFlag R.flags = 0 ∨ R.items = [] → ∀ v,
      VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v)
    (reject : witnessFlag R.flags ≠ 0 → R.items ≠ [] → ∀ v,
      VerifyDone p H S base start fs R mine k 0 42 v → Served p lib post v) :
    Served p lib post u := by
  refine afterProgram fixed h site none fun v site h => ?_
  refine afterTest fixed h site fun w site value h => ?_
  rw [bare] at value
  obtain ⟨b0, b1, -⟩ := h.stackBounds
  obtain ⟨pc, r, f, m, fsU⟩ := w
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t0, t2, t12, same⟩ := bareReturn (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) r5
    value (h.cells (88#64, 4, R.flags) (by simp [testCells, VerifyCall.cells])) clean
    (h.cells (32#64, 4, witnessFlag R.flags) (by simp [testCells])) b0 b1
  have site (pc : Word) (at_ : t.pc = pc) : VerifySite fsU R pc t := ⟨at_, tlsT,
    path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩
  refine .code path ?_
  by_cases off : witnessFlag R.flags = 0
  · exact leaveAccept fixed (same.symm ▸ h.forget test_late)
      (site _ (pcT.trans (ite_eq_left off))) t0 t2 (lowByte_eq t12 r12) (accept (.inl off))
  · exact leaveTested fixed (same.symm ▸ h) (by simp [testCells])
      (by simp [testCells, VerifyCall.cells]) test_late (site _ (pcT.trans (ite_eq_right off)))
      t0 t2 (lowByte_eq t12 r12) (fun empty => accept (.inr empty)) (reject off)

/-- The variables if there is no copy of the stack. -/
def plainCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (24#64, 4, 0) :: (56#64, 8, R.lock) :: R.cells

/-- Without both flags the function returns true. -/
theorem afterPlain (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (plainCells R) out cap rows out' cap' rows' [])
    (site : RunSite fs R (verifyEntry + 950) u) (old : witnessFlag R.flags = 0)
    (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, keep, cells⟩ := plainTest (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) r5
    (h.cells (88#64, 4, R.flags) (by simp [plainCells, VerifyCall.cells]))
    (h.cells _ List.mem_cons_self) old clean
  have kept := h.cells.changes keep (spots_apart (by
    have slots : cellSlots (plainCells R) = (24#64, 4) :: (56#64, 8) :: cellSlots R.cells := rfl
    rw [slots, cells_slots]
    decide))
  have h1 := h.changes (news := lateCells R) fixed keep (by decide) (by decide) fun v mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact cells _ List.mem_cons_self
    · exact kept v (by simp [plainCells, VerifyCall.cells, mem])
  exact .code path (leaveLoad fixed h1 ⟨pcT, tlsT, path.direction.trans df, t4.trans r4,
    t5.trans r5, t15.trans r15⟩ (lowByte_eq t12 r12) next)

end BtcLean.Impl.ISA.X86.ScriptHash
