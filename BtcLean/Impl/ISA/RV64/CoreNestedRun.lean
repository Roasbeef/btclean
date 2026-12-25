import BtcLean.Impl.ISA.Core.WitnessParts
import BtcLean.Impl.ISA.RV64.CoreNestedLeave
import BtcLean.Impl.ISA.RV64.CoreWitnessRun
import BtcLean.Impl.ISA.Spend.WitnessVersions

/-!
  # The nested witness program runs on RV64

  Checked claims:
  * If the unlocking script is the push of the redeem script, the call returns
    the verdict and the status of VerifyWitnessProgram.
  * Otherwise it returns false with the status for a nested mismatch.
  * Every block of the call is released.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus push_short Reported)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' dst new : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l need pl version cap cap' : Nat} {row row' : StackRow}
  {rows rows' : List StackRow} {code program : List UInt8} {verdict : Except SpendError Unit}
  {u : State} {post : State → Prop}

/-- The variables lie above the stack of the call. -/
private theorem nestOver : Over (nestCells R dst l version new pl) :=
  fun z mem => (show ∀ z ∈ nestSlots, SlotsApart (18446744073709483120#64, 68496) z ∧
    (z.1 + 68496#64).toNat + z.2 ≤ 69216 by decide) z (nestSlots_all z mem)

/-- VerifyWitnessProgram runs. -/
private theorem nestedProgram (fixed : VerifyFixed p H lib S base start R)
    (linked : CoreWitness.Linked p base) (plain : R.flags &&& 64#64 = 0)
    (runs : CoreWitness.ProgramRuns p H lib S base R.cell version true program R.flags R.checker
      R.witness need verdict) (few : version < 2 ^ 31)
    (h : VerifyStage H S base start R mine (k + need) u.mem
      (nestCells R dst l version new program.length) out cap rows out' cap' rows'
      ((new, program.length) :: temp)) (small : program.length ≤ 40)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1960) u)
    (next : ∀ v status, Reported verdict status →
      VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1978) v →
      v.regs 10 = spendValue verdict → readLE v.mem R.err 4 = status →
      VerifyStage H S base start R mine k v.mem (nestCells R dst l version new program.length)
        out cap rows out' cap' rows' ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  have place := h.cells (0#64, 8, R.sp + 104#64) (by simp [nestCells])
  dsimp only at place
  rw [BitVec.add_zero] at place
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1960 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path, pc, link, regs, a0, a1, a2, a3, a4, a5, a6, same⟩ := nestedCall
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold
    (h.cells (52#64, 4, word version) (by simp [nestCells])) few place
  rw [← same] at h bytes
  refine .code path (callProgram fixed linked plain runs h nestOver List.mem_cons_self
    (by simp [nestCells]) (by simp [nestCells]) small bytes pc link (by decide)
    (nestedRegs regs).1 a0 a1 a2 a3 a4 a5 a6 fun v status told siteV value code h1 => ?_)
  exact next v status told ⟨siteV.pc, backRegs regs siteV nestedOwn⟩ value code h1

/-- The variables after the program. -/
private abbrev doneCells (R : VerifyCall) (dst : Word) (l version : Nat) (had new : Word)
    (pl : Nat) : List (Word × Nat × Word) :=
  [(16#64, 8, had)] ++ nestCells R dst l version new pl

/-- They are apart from everything that the resize changes. -/
private theorem doneBelow {had : Word} : Below (doneCells R dst l version had new pl) := by
  refine ⟨nestAbove [(16#64, 8)] rfl (by decide), fun o mem z mem' => ?_⟩
  exact (show ∀ o ∈ (64#64, 8) :: cutSlots, ∀ z ∈ [((16#64 : Word), 8)] ++ nestSlots,
    SlotsApart o z by decide) o mem z (nestMore rfl z mem')

/-- The result is stored. -/
private theorem doneStage {had : Word} (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k m (nestCells R dst l version new pl) out cap rows out'
      cap' rows' temp) :
    VerifyStage H S base start R mine k (storeLE 8 m (R.sp + 16#64) had)
      (doneCells R dst l version had new pl) out cap rows out' cap' rows' temp :=
  h.put fixed 16#64 8 (fun m a => X86.StackReads.eight ..) (by decide) (by decide) fun z mem =>
    (show ∀ z ∈ nestSlots, SlotsApart (16#64, 8) z by decide) z (nestSlots_all z mem)

/-- After success the stack is cut to one element, the redeem script goes back
and the call returns true. -/
private theorem nestedSuccess (fixed : VerifyFixed p H lib S base start R)
    (linked : CoreWitness.Linked p base)
    (h : VerifyStage H S base start R mine k u.mem (nestCells R dst l version new pl) out cap
      [row, row'] out' cap' rows' ((new, pl) :: heldBlocks dst l))
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1978) u)
    (value : u.regs 10 = 1) (small : l ≤ 520) (some : new ≠ 0) (few : pl < 2 ^ 64)
    (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have less : ∀ v ∈ programCells R new pl, v ∈ doneCells R dst l version 1 new pl :=
    fun v mem => List.mem_cons_of_mem _ (nestLeave v mem)
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1978 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path, pc, link, regs, a0, a1, same⟩ := nestedPassed
    (fixed.linked.work fixed.ses h.work) room hold value
  have h1 := doneStage (had := 1) fixed h
  rw [← same] at h1
  refine .code path (cutStack (init := [row]) (row := row') fixed linked h1 doneBelow (by simp) pc
    link (nestedRegs regs).1 (by decide) a0 a1 fun v back h2 => ?_)
  have regsV := backRegs regs back nestedOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 1992 := back.pc
  dsimp only at *
  obtain ⟨t, path2, same, rest⟩ := passedSize (dst := dst) (fixed.linked.work fixed.ses h2.work)
    room regsV small clean (h2.cells (180#64, 4, heldSize l) (by simp [nestCells]))
    fun long => h2.cells (152#64, 8, dst) (by simp [nestCells, long])
  refine .code path2 ?_
  rw [← same] at h2
  by_cases le : l ≤ 28
  · rw [ite_eq_left le] at rest
    rw [show heldBlocks dst l = [] from ite_eq_left le] at h2
    exact leaveProgramAccept fixed (h2.forget less) some few ⟨rest.1, rest.2⟩ next
  · rw [ite_eq_right le] at rest
    rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h2
    obtain ⟨pc, link, arg, regsT⟩ := rest
    refine (h2.permTemp (.swap _ _ _)).giveBack fixed doneBelow.1
      ⟨pc, rfl, link, (nestedRegs regsT).1, fun _ _ => rfl⟩ (by decide) arg fun v back _ h3 => ?_
    have regsV := backRegs regsT back nestedOwn
    obtain ⟨pcU, g, m1⟩ := v
    obtain rfl : pcU = verifyEntry + 2026 := back.pc
    dsimp only at *
    obtain ⟨w, path3, pcW, regsW, same3⟩ := passedJoin (fixed.linked.work fixed.ses h3.work) room
      regsV clean (h3.cells (16#64, 8, 1) (by simp))
    exact .code path3 (leaveProgramAccept fixed (same3.symm ▸ h3.forget less) some few
      ⟨pcW, regsW⟩ next)

/-- After a failure of the program the call returns false with its status. -/
private theorem nestedError (fixed : VerifyFixed p H lib S base start R) {status : Word}
    (h : VerifyStage H S base start R mine k u.mem (nestCells R dst l version new pl) out cap
      rows out' cap' rows' ((new, pl) :: heldBlocks dst l))
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1978) u)
    (value : u.regs 10 = 0) (small : l ≤ 520) (some : new ≠ 0) (few : pl < 2 ^ 64)
    (code : readLE u.mem R.err 4 = status)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 status v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1978 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := nestedFailed (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold value
  have h1 := (doneStage (had := 0) fixed h).forget fun v mem => List.mem_cons_of_mem _ mem
  rw [← same] at h1
  refine .code path (nestedFailure fixed h1 small some few ⟨pc, regs⟩ ?_ next)
  rw [same, fixed.statusPut _ _ _ (by decide)]
  exact code

/-- From the end of a successful redeem script to the return, for a redeem
script that is a witness program. -/
theorem afterNested (fixed : VerifyFixed p H lib S base start R)
    (linked : CoreWitness.Linked p base) (plain : R.flags &&& 64#64 = 0)
    (clean : R.flags &&& 256#64 = 0) (on : witnessFlag R.flags ≠ 0)
    (some : Script.witnessProgram? code = some (version, program))
    (runs : R.sigCode = Script.pushEncoding code →
      CoreWitness.ProgramRuns p H lib S base R.cell version true program R.flags R.checker
        R.witness need verdict)
    (h : HeldStage H S base start R mine (k + need + 3) u.mem dst code.length out cap rows out'
      cap' rows' (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (two : R.sigCode = Script.pushEncoding code → ∃ a b, rows = [a, b])
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1544) u)
    (next : ∀ v, (if R.sigCode = Script.pushEncoding code then
        VerifyDone p H S base start R mine k (spendValue verdict) (spendStatus verdict) v
      else VerifyDone p H S base start R mine k 0 41 v) → Served p lib post v) :
    Served p lib post u := by
  have short := held.small
  have few := push_short code
  obtain ⟨op, size, shape, four, le, -⟩ := program_parts some
  have small : program.length ≤ 40 := by
    rw [shape] at le
    simp only [List.length_cons] at le
    omega
  have word31 : version < 2 ^ 31 := by
    have := Spend.witnessVersion_le some
    omega
  refine nestedFound fixed h held site on some fun v new siteV value nonzero bytes held h => ?_
  refine nestedVector fixed h siteV value held (by omega) (by omega) bytes fun c cp push => ?_
  refine nestedMatch fixed linked push short (by omega) fun w d c size ptr siteW kind far bytes h =>
    ?_
  by_cases same : R.sigCode = Script.pushEncoding code
  · rw [ite_eq_left same] at siteW
    simp only [same, ↓reduceIte] at next
    refine dropMatched fixed h siteW kind (by omega) (by omega) far bytes fun x siteX bytes h => ?_
    refine nestedProgram fixed linked plain (runs same) word31 h small bytes siteX
      fun y _ told siteY value status h => ?_
    cases verdict with
    | error e =>
      exact nestedError fixed h siteY value short nonzero (by omega)
        (status.trans (told e rfl)) next
    | ok a =>
      obtain ⟨row, row', rfl⟩ := two same
      exact nestedSuccess fixed linked h siteY value short nonzero (by omega) clean next
  · rw [ite_eq_right same] at siteW
    simp only [same, ↓reduceIte] at next
    exact dropOther fixed h siteW kind (by omega) far fun x siteX status h =>
      nestedFailure fixed (h.fewer (j := need)) short nonzero (by omega) siteX status next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
