import BtcLean.Impl.ISA.X86.ScriptHashResult
import BtcLean.Impl.ISA.X86.WitnessScriptRelease

/-!
  # The verdict of ExecuteWitnessScript on x86-64

  After EvalScript the function asks for exactly one element that is true.

  Checked claims:
  * The return value and the status are those of the reference rule.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (verdictWord statusOf)
open BtcLean.Impl.ISA.X86.ScriptHash (lowByte_eq spendValue spendStatus)
open BtcLean.Script (ScriptError SpendError castToBool)
open StackBlock (spots)

/-- The verdict once the script has run with `result`. -/
def leftRule : Except ScriptError (List (List UInt8)) → Except SpendError Unit
  | .error e => .error (.script e)
  | .ok [top] => if castToBool top then .ok () else .error .evalFalse
  | .ok _ => .error .cleanStack

/-- The verdict for the stack `items`, for which the script has `result`. -/
def itemsRule (items : List (List UInt8)) (result : Except ScriptError (List (List UInt8))) :
    Except SpendError Unit :=
  if items.any (fun item => 520 < item.length) then .error (.script .pushSize) else leftRule result

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs out status : Word} {C : ExecuteCall}
  {mine : List (Word × Nat)} {k cap : Nat} {rows : List StackRow}
  {u : State} {post : State → Prop} {result : Except ScriptError (List (List UInt8))}

/-- This is the reference rule for version 0. -/
theorem itemsRule_eq {flags : Script.Flags} {checker : Script.SignatureChecker} {weight : Int}
    {code : List UInt8} {items : List (List UInt8)} :
    Script.executeWitnessScript flags .witnessV0 checker weight code items =
      itemsRule items (Script.eval flags .witnessV0 checker weight code items) := by
  simp only [Script.executeWitnessScript, itemsRule, reduceCtorEq, false_and, ↓reduceIte]
  split
  · rfl
  · cases Script.eval flags .witnessV0 checker weight code items with
    | error e => rfl
    | ok stack =>
      match stack with
      | [] => rfl
      | [top] => rfl
      | _ :: _ :: _ => rfl

/-- A stored status is read back. -/
theorem status_read {m : Memory} {a w : Word} (low : (w.truncate 32).zeroExtend 64 = w) :
    readLE (storeLE 4 m a w) a 4 = w := (StackReads.four ..).trans low

/-- The status word may be stored. -/
theorem ExecuteStage.stored {m heap : Memory} {w : Word}
    (h : ExecuteStage H S base start C mine k m C.cells out cap rows)
    (fixed : ExecuteFixed p H lib S base fs C) (same : heap = storeLE 4 m C.err w) :
    ExecuteStage H S base start C mine k heap C.cells out cap rows := by
  subst same
  have errIn : (C.err, 4) ∈ C.rest := by simp [ExecuteCall.rest]
  have keep : Changes ([(C.err, 4)] ++ spots C.sp []) m (storeLE 4 m C.err w) := by
    simpa [spots] using storeLE_changes
  refine h.changes fixed keep (List.forall_mem_singleton.mpr ⟨_, errIn, .refl⟩)
    (by simp [FrameShape.Fits]) (by simp) (h.state.cells.changes keep ?_)
  intro r mem q mem'
  obtain rfl : r = (C.err, 4) := by simpa [spots] using mem
  exact ((fixed.apart _ errIn).mono (executeShape.slots cells_clear.fits q mem')).symm

/-- The function fails with the stored status. -/
theorem executeFail (world : ExecuteSetting p H lib S base start fs C)
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (pc : u.pc = executeEntry + 413) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp) (frame : u.regs 5 = C.sp + 144#64)
    (last : u.regs 12 = out + word (24 * rows.length)) (first : u.regs 14 = out)
    (code : readLE u.mem C.err 4 = status)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k 0 status v → Served p lib post v) :
    Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have := h.stack.fits
  have := h.stack.small
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, t, path, pcT, tlsT, r15, regs, same⟩ := failStart (f := f) (fs := fsV) linked last
    first
  have test : (out + word (24 * rows.length) = out) ↔ rows = [] := by
    rw [← List.length_eq_zero_iff]
    constructor
    · intro eq
      by_contra some
      exact absurd (beq_iff_eq.mpr eq) (by
        rw [Counts.differ out (by omega) (by omega)]
        decide)
    · intro none
      rw [none]
      exact BitVec.add_zero _
  simp only [test] at pcT
  exact .code path (executeRelease world ⟨pcT, tlsT, path.direction.trans df,
    (regs 4 (by decide)).trans top, (regs 5 (by decide)).trans frame,
    (regs 12 (by decide)).trans last, (regs 14 (by decide)).trans first,
    congrArg (BitVec.truncate 8) r15⟩ (same.symm ▸ h) (same.symm ▸ code) next)

/-- From the return of EvalScript to the return of ExecuteWitnessScript. -/
theorem executeVerdict (world : ExecuteSetting p H lib S base start fs C)
    (h : ExecuteStage H S base start C mine k u.mem C.cells out cap rows)
    (short : ∀ row ∈ rows, row.bytes.length ≤ 520)
    (pc : u.pc = executeEntry + 803) (tls : u.fsBase = fs) (df : u.directionFlag = false)
    (top : u.regs 4 = C.sp + 18446744073709551600#64) (frame : u.regs 5 = C.sp + 144#64)
    (value : (u.regs 0).truncate 8 = (verdictWord result).truncate 8)
    (code : readLE u.mem C.err 4 = statusOf result)
    (left : ∀ stack, result = .ok stack → stackItems rows = stack)
    (next : ∀ v, ExecuteDone p H S base start fs C mine k (spendValue (leftRule result))
      (spendStatus (leftRule result)) v → Served p lib post v) : Served p lib post u := by
  have fixed := world.fixed
  have linked := world.linked.work fixed.ses h.state.work
  have few : rows.length ≤ 8000512 := h.stack.fits.trans h.stack.small
  have last := h.stack.last
  rw [BitVec.add_assoc, show (64#64 : Word) + 8#64 = 72#64 by decide] at last
  have own := fixed.ses.writable h.state.work (r := (C.err, 4))
    ⟨S, List.mem_cons_self, fixed.inside _ (by simp [ExecuteCall.rest])⟩ (by simp)
  obtain ⟨pcU, r, f, m, fsV⟩ := u
  dsimp only at *
  subst pc tls
  cases result with
  | error e =>
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r12, r14, -, same⟩ := runBack (ok := False)
      (f := f) (fs := fsV) linked fixed.room top frame (value.trans (by simp [verdictWord]))
      h.stack.first last
    rw [ite_eq_right not_false] at pcT
    exact .code path (executeFail world (same.symm ▸ h) pcT tlsT (path.direction.trans df) topT
      frameT r12 r14 (same.symm ▸ code) next)
  | ok stack =>
    have items := left stack rfl
    obtain ⟨-, t, path, pcT, tlsT, topT, frameT, r12, r14, r15, same⟩ := runBack (ok := True)
      (f := f) (fs := fsV) linked fixed.room top frame (value.trans (by simp [verdictWord]))
      h.stack.first last
    rw [ite_eq_left trivial] at pcT
    refine .code path ?_
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := t
    dsimp only at *
    subst pcT tlsT same
    have dfT := path.direction.trans df
    have errAt := h.state.cells (24#64, 8, C.err) (by simp [ExecuteCall.cells])
    obtain ⟨-, w, path', pcW, tlsW, regs, same⟩ := runCount (f := fV) (fs := fsW) linked fixed.room
      frameT r12 r14 few errAt world.errSome own
    have dfW := path'.direction.trans dfT
    refine .code path' ?_
    by_cases one : rows.length = 1
    · simp only [one, ↓reduceIte] at pcW same
      obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp one
      obtain rfl : stack = [row.bytes] := by simpa [stackItems] using items.symm
      have now := h.now fixed (i := 0) (by simp)
      simp only [List.getElem_cons_zero, Nat.mul_zero, show word 0 = 0#64 from rfl,
        BitVec.add_zero] at now
      have r12W := ((regs 12 (by decide)).trans r12).trans
        (show out + word (24 * [row].length) = out + 24#64 from rfl)
      have r14W := (regs 14 (by decide)).trans r14
      have topW := (regs 4 (by decide)).trans topT
      have frameW := (regs 5 (by decide)).trans frameT
      have r15W := lowByte_eq (regs 15 (by decide)) (r15 trivial)
      obtain ⟨pcX, rX, fX, mX, fsX⟩ := w
      dsimp only at *
      subst pcW tlsW same
      obtain ⟨-, y, path, pcY, tlsY, regsY, same⟩ := verdictTest (f := fX) (fs := fsX) linked r12W
        now.read now.first now.last (short row (by simp)) now.source now.data
      have at_ (j : Nat) (out : j ∉ verdictRegs) := regsY j out
      have dfY := path.direction.trans dfW
      obtain ⟨pcZ, rY, fY, mY, fsY⟩ := y
      dsimp only at *
      subst tlsY same
      refine .code path ?_
      by_cases true_ : castToBool row.bytes
      · simp only [true_, ↓reduceIte] at pcY
        subst pcY
        obtain ⟨-, z, path, pcZ, tlsZ, regsZ, same⟩ := verdictTrue (r := rY) (f := fY)
          (fs := fsY) linked ((at_ 12 (by decide)).trans r12W) ((at_ 14 (by decide)).trans r14W)
        have rule : leftRule (.ok [row.bytes]) = .ok () := by simp [leftRule, true_]
        rw [rule] at next
        exact .code path (executeRelease world (rows := [row]) ⟨pcZ, tlsZ, path.direction.trans dfY,
          (regsZ 4).trans ((at_ 4 (by decide)).trans topW),
          (regsZ 5).trans ((at_ 5 (by decide)).trans frameW),
          (regsZ 12).trans ((at_ 12 (by decide)).trans r12W),
          (regsZ 14).trans ((at_ 14 (by decide)).trans r14W),
          (lowByte_eq (regsZ 15) (lowByte_eq (at_ 15 (by decide)) r15W)).trans (by decide)⟩
          (same.symm ▸ h) (same.symm ▸ code) next)
      · simp only [true_, Bool.false_eq_true, ↓reduceIte] at pcY
        subst pcY
        obtain ⟨-, z, path, pcZ, tlsZ, r15Z, regsZ, same⟩ := verdictFalse (r := rY) (f := fY)
          (fs := fsY) linked fixed.room ((at_ 5 (by decide)).trans frameW)
          ((at_ 12 (by decide)).trans r12W) ((at_ 14 (by decide)).trans r14W) errAt world.errSome
          own
        have rule : leftRule (.ok [row.bytes]) = .error .evalFalse := by simp [leftRule, true_]
        rw [rule] at next
        exact .code path (executeRelease world (rows := [row]) ⟨pcZ, tlsZ, path.direction.trans dfY,
          (regsZ 4 (by decide) (by decide)).trans ((at_ 4 (by decide)).trans topW),
          (regsZ 5 (by decide) (by decide)).trans ((at_ 5 (by decide)).trans frameW),
          (regsZ 12 (by decide) (by decide)).trans ((at_ 12 (by decide)).trans r12W),
          (regsZ 14 (by decide) (by decide)).trans ((at_ 14 (by decide)).trans r14W),
          congrArg (BitVec.truncate 8) r15Z⟩ (h.stored fixed same)
          (same ▸ status_read (by decide)) next)
    · simp only [one, ↓reduceIte] at pcW same
      have rule : leftRule (.ok stack) = .error .cleanStack := by
        have count : stack.length ≠ 1 := by rwa [← items, stackItems_length]
        match stack with
        | [] => rfl
        | [_] => exact absurd rfl count
        | _ :: _ :: _ => rfl
      rw [rule] at next
      exact executeFail world (h.stored fixed same) pcW tlsW dfW
        ((regs 4 (by decide)).trans topT) ((regs 5 (by decide)).trans frameT)
        ((regs 12 (by decide)).trans r12) ((regs 14 (by decide)).trans r14)
        (same ▸ status_read (by decide)) next

end BtcLean.Impl.ISA.X86.Witness
