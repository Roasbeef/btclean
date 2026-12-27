import BtcLean.Impl.ISA.RV64.CoreExecuteRelease
import BtcLean.Impl.ISA.Spend.WitnessItems
import BtcLean.Impl.ISA.X86.ScriptHashResult

/-!
  # The verdict of ExecuteWitnessScript on RV64

  After EvalScript the function asks for exactly one element that is true.

  Checked claims:
  * The return value and the status are those of the reference rule.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Spend (leftRule itemsRule)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (ScriptError castToBool)
open CoreEval (Regs verdictWord statusOf)
open CoreScriptHash (VerifySite)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out status : Word} {C : ExecuteCall}
  {mine : List (Word × Nat)} {k cap : Nat} {rows : List StackRow}
  {u : State} {post : State → Prop} {result : Except ScriptError (List (List UInt8))}

/-- A stored status is read back. -/
theorem status_read {m : Memory} {a w : Word} (low : (w.truncate 32).zeroExtend 64 = w) :
    readLE (storeLE 4 m a w) a 4 = w := (X86.StackReads.four ..).trans low

/-- The status word may be stored. -/
theorem ExecuteStage.stored {m heap : Memory} {w : Word}
    (h : ExecuteStage H S base start C mine k m C.cells out cap rows)
    (fixed : ExecuteFixed p H lib S base C) (same : heap = storeLE 4 m C.err w) :
    ExecuteStage H S base start C mine k heap C.cells out cap rows := by
  subst same
  have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) m (storeLE 4 m C.err w) := by
    simpa [spots] using storeLE_changes
  refine h.changes fixed keep (List.forall_mem_singleton.mpr ⟨_, errIn, .refl⟩)
    (by simp [FrameShape.Fits]) (by simp) (h.state.cells.changes keep ?_)
  intro r mem q mem'
  obtain rfl : r = (C.err, 4) := by simpa [spots] using mem
  exact ((fixed.apart _ errIn).mono (executeShape.slots execute_clear.fits q mem')).symm

/-- The status word may be written. -/
theorem ExecuteSetting.errWrite (world : ExecuteSetting p H lib S base start C) :
    DataAccess p.writable C.err 4 :=
  ⟨world.errEven, (world.fixed.ses.stack (r := (C.err, 4))
    (world.fixed.inside _ (by simp [ExecuteCall.rest]))).2⟩

/-- The end of the elements is their start only for an empty stack. -/
theorem end_start (few : rows.length ≤ 8000512) :
    (out + word (24 * rows.length) = out) ↔ rows = [] := by
  rw [← List.length_eq_zero_iff]
  constructor
  · intro eq
    by_contra some
    exact absurd (beq_iff_eq.mpr eq) (by
      rw [X86.Counts.differ out (by omega) (by omega)]
      decide)
  · intro none
    rw [none]
    exact BitVec.add_zero _

/-- From the return of EvalScript to the return of ExecuteWitnessScript. -/
theorem executeVerdict (world : ExecuteSetting p H lib S base start C)
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (site : VerifySite C.main (executeEntry + 516) u)
    (value : u.regs 10 = verdictWord result) (code : readLE u.mem C.err 4 = statusOf result)
    (left : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, ExecuteDone p H S base start C mine k (spendValue (leftRule result))
      (spendStatus (leftRule result)) v → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have few : rows.length ≤ 8000512 := h.stack.fits.trans h.stack.small
  have last := h.stack.last
  rw [BitVec.add_assoc, show (32#64 : Word) + 8#64 = 40#64 by decide] at last
  have own := world.errWrite
  obtain ⟨pcU, r, m⟩ := u
  obtain ⟨pc, hold⟩ := site
  dsimp only at *
  subst pc
  cases result with
  | error e =>
    obtain ⟨⟨pcT, rT, mT⟩, path, pcE, regs, -, same⟩ := runBack (ok := False) linked fixed.room hold
      (value.trans (by simp [verdictWord])) h.stack.first last
    rw [ite_eq_right not_false] at pcE
    dsimp only at *
    subst pcE same
    refine .code path ?_
    obtain ⟨w, path, pcW, regs, same⟩ := failStart linked regs
    simp only [end_start few] at pcW
    exact .code path (executeRelease world ⟨pcW, regs⟩ (same.symm ▸ h) (same.symm ▸ code) next)
  | ok stack =>
    have items := left stack rfl
    obtain ⟨⟨pcT, rT, mT⟩, path, pcE, regs, r18, same⟩ := runBack (ok := True) linked fixed.room
      hold (value.trans (by simp [verdictWord])) h.stack.first last
    rw [ite_eq_left trivial] at pcE
    dsimp only at *
    subst pcE same
    refine .code path ?_
    obtain ⟨⟨pcW, rW, mW⟩, path, rest⟩ := runCount linked regs few world.errSome own
    refine .code path ?_
    by_cases one : rows.length = 1
    · simp only [one, ↓reduceIte] at rest
      obtain ⟨pcE, held, r18', same⟩ := rest
      subst pcE same
      obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp one
      obtain rfl : stack = [row.bytes] := by simpa [stackItems] using items.symm
      have now := h.now fixed (i := 0) (by simp)
      simp only [List.getElem_cons_zero, Nat.mul_zero, show word 0 = 0#64 from rfl,
        BitVec.add_zero] at now
      obtain ⟨⟨pcY, rY, mY⟩, path, pcE, regs, value, same⟩ := verdictTest linked held
        (r18'.trans (r18 trivial)) now.read now.even now.first now.last (short row (by simp))
        now.source now.data
      dsimp only at *
      subst same
      refine .code path ?_
      by_cases true_ : castToBool row.bytes
      · simp only [true_, ↓reduceIte] at pcE
        subst pcE
        obtain ⟨z, path, pcZ, regs, same⟩ := verdictTrue linked regs value
        have rule : leftRule (.ok [row.bytes]) = .ok () := by simp [leftRule, true_]
        rw [rule] at next
        exact .code path (executeRelease world (rows := [row]) ⟨pcZ, regs⟩
          (same.symm ▸ h) (same.symm ▸ code) next)
      · simp only [true_, Bool.false_eq_true, ↓reduceIte] at pcE
        subst pcE
        obtain ⟨⟨pcZ, rZ, mZ⟩, path, pcE, regs, same⟩ := verdictFalse linked regs world.errSome own
        have h1 := h.stored fixed same
        dsimp only at *
        subst pcE
        refine .code path ?_
        obtain ⟨z, path, pcZ, regs, same'⟩ := checkZero (world.linked.work fixed.ses h1.state.work)
          regs
        have rule : leftRule (.ok [row.bytes]) = .error .evalFalse := by simp [leftRule, true_]
        rw [rule] at next
        exact .code path (executeRelease world (rows := [row]) ⟨pcZ, regs⟩ (same'.symm ▸ h1)
          (by rw [same', same]; exact status_read (by decide)) next)
    · simp only [one, ↓reduceIte] at rest
      obtain ⟨pcE, regs, same⟩ := rest
      have rule : leftRule (.ok stack) = .error .cleanStack := by
        have count : stack.length ≠ 1 := by rwa [← items, stackItems_length]
        match stack with
        | [] => rfl
        | [_] => exact absurd rfl count
        | _ :: _ :: _ => rfl
      rw [rule] at next
      exact executeRelease world ⟨by simpa only [List.length_eq_zero_iff] using pcE, regs⟩
        (h.stored fixed same) (same ▸ status_read (by decide)) next

end BtcLean.Impl.ISA.RV64.CoreWitness
