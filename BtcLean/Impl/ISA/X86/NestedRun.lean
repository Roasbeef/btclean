import BtcLean.Impl.ISA.Spend.WitnessVersions
import BtcLean.Impl.ISA.X86.NestedLeave
import BtcLean.Impl.ISA.X86.NestedRules
import BtcLean.Impl.ISA.X86.WitnessRun

/-!
  # The nested witness program runs on x86-64

  Checked claims:
  * The program runs with the witness of the caller, and its verdict and
    status become those of VerifyScript.
  * If the redeem script is a witness program, the unlocking
    script must be one push of it. Otherwise the status is the one for a
    malleated P2SH witness spend.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out stop out' dst new keep had a : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l need pl version cap cap' : Nat} {row row' : StackRow}
  {rows rows' : List StackRow} {code program : List UInt8} {verdict : Except SpendError Unit}
  {u : State} {post : State → Prop}

/-- The variables lie above the stack of the call. -/
private theorem runOver : Over (runCells keep ++ nestCells R dst l version new pl a cap') :=
  fun z mem => (show ∀ z ∈ [((56#64 : Word), 8)] ++ nestSlots,
    SlotsApart (18446744073709551592#64, 24) z ∧ SlotsApart (18446744073709483056#64, 68552) z ∧
      (z.1 + 68560#64).toNat + z.2 ≤ 69328 by decide) z (nestMore rfl z mem)

/-- VerifyWitnessProgram runs, and its verdict decides the branch. -/
private theorem nestedProgram (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base) (flagsWord : (R.flags.truncate 32).zeroExtend 64 = R.flags)
    (plain : R.flags &&& 64#64 = 0)
    (runs : Witness.ProgramRuns p H lib S base fs version true program R.flags R.checker R.witness
      need verdict) (word32 : version < 2 ^ 32)
    (h : VerifyStage H S base start R mine (k + need) u.mem (runCells keep ++
      nestCells R dst l version new program.length a cap') out cap rows out' cap' rows'
      ((new, program.length) :: temp)) (small : program.length ≤ 40)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (site : NestedSite fs R out stop out' (verifyEntry + 3352) u)
    (next : ∀ v, NestedSite fs R out stop out' (match verdict with
        | .ok _ => verifyEntry + 3413
        | .error _ => verifyEntry + 2855) v →
      Witness.Reported verdict (readLE v.mem R.err 4) →
      VerifyStage H S base start R mine k v.mem ((8#64, 1, spendValue verdict) ::
        (runCells keep ++ nestCells R dst l version new program.length a cap')) out cap rows out'
        cap' rows' ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 3352 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h bytes
  subst at_ at'
  obtain ⟨-, c, path, heap, keep, arg, call, c7, c6, c2, c1, c8, c9⟩ := nestedCall (f := f)
    (checker := R.checker) (wit := R.witness) (flags := R.flags) (version := word version)
    (fixed.linked.work fixed.ses h.work) room site.top site.frame site.err (fun v mem =>
      h.cells v (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp [nestCells, VerifyCall.cells]))
  refine .code path (callProgram fixed linked flagsWord plain runs word32 arg h runOver
    List.mem_cons_self (by simp [nestCells]) (by simp [nestCells]) small bytes keep call
    (path.direction.trans site.direction) (by decide) c7
    (c6.trans (Counts.low word32)) c2 (c1.trans flagsWord) c8 c9
    fun v back value status h2 => ?_)
  obtain ⟨pcV, topV, keptV, tlsV, dfV⟩ := back
  obtain ⟨v3, v5, v12, v13, v14, v15⟩ := calleeSaved_all.mp keptV
  obtain ⟨pcW, g, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV
  have low : (g 0).truncate 8 = (spendValue verdict).truncate 8 := congrArg _ value
  obtain ⟨-, w, path2, pcW, tlsW, w4, regs, memW⟩ := nestedReturn (f := f2) (r := g) (fs := fs2)
    (fixed.linked.work fixed.ses h2.work) room topV (v5.trans site.frame) low
    (by cases verdict <;> simp [spendValue])
  have h3 := h2.put fixed 8#64 1 (fun m a => StackReads.one ..) (w := g 0) (by decide) (by decide)
    fun z mem => (show ∀ z ∈ [((56#64 : Word), 8)] ++ nestSlots, SlotsApart (8#64, 1) z by
      decide) z (nestMore rfl z mem)
  rw [← memW, value, verdictByte] at h3
  refine .code path2 (next w ?_ ?_ h3)
  · refine ⟨pcW.trans ?_, tlsW, path2.direction.trans dfV, w4,
      (regs 5 (by simp)).trans (v5.trans site.frame), (regs 15 (by simp)).trans
        (v15.trans site.err), lowByte_eq ((regs 12 (by simp)).trans v12) site.low,
      (regs 13 (by simp)).trans (v13.trans site.stack), (regs 3 (by simp)).trans
        (v3.trans site.last), (regs 14 (by simp)).trans (v14.trans site.copy)⟩
    cases verdict <;> rfl
  · rw [memW, fixed.statusPut _ _ (by decide)]
    exact status

/-- The variables after the program. -/
private abbrev doneCells (keep had : Word) : List (Word × Nat × Word) :=
  [(8#64, 1, had), (56#64, 8, keep)]

/-- They are apart from everything that the resize changes. -/
private theorem doneBelow : Below (doneCells keep had ++
    nestCells R dst l version new pl a cap') := by
  refine ⟨nestAbove [(8#64, 1), (56#64, 8)] rfl (by decide), fun o mem z mem' => ?_⟩
  exact (show ∀ o ∈ (120#64, 8) :: cutSlots, ∀ z ∈ [((8#64 : Word), 1), (56#64, 8)] ++ nestSlots,
    SlotsApart o z by decide) o mem z (nestMore rfl z mem')

/-- The success exit needs some of the variables. -/
private theorem doneLeave : ∀ v ∈ programCells R new pl,
    v ∈ doneCells keep had ++ nestCells R dst l version new pl a cap' := by
  intro v mem
  simp only [programCells, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · simp [nestCells]
  · simp [nestCells]
  · refine List.mem_append_right _ (List.mem_append_right [_, _, _, _, _, _]
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem))))

/-- After success the stack is cut to one element. -/
private theorem nestedCutAfter (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base)
    (h : VerifyStage H S base start R mine k u.mem (doneCells keep 1 ++
      nestCells R dst l version new pl a cap') out cap [row, row'] out' cap' rows' temp)
    (site : NestedSite fs R out stop out' (verifyEntry + 3413) u) (small : l ≤ 520)
    (next : ∀ v, NestedSite fs R out stop out'
        (if l ≤ 28 then verifyEntry + 3443 else verifyEntry + 3697) v →
      VerifyStage H S base start R mine k v.mem (doneCells keep 1 ++
        nestCells R dst l version new pl a cap') out cap [row] out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 3413 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h
  subst at_ at'
  obtain ⟨-, c, path, call, c7, c6⟩ := nestedCut (f := f) (out := R.sp + 112#64)
    (fixed.linked.work fixed.ses h.work) room site.top site.frame
    (h.cells (48#64, 8, R.sp + 112#64) (by simp [nestCells, VerifyCall.cells]))
  refine .code path (cutStack (init := [row]) (row := row') fixed linked h doneBelow call
    (path.direction.trans site.direction) (by decide) c7 c6 fun v back h2 => ?_)
  have site1 := site.returned back
  obtain ⟨pc, g, f2, m2, fsV⟩ := v
  have at_ : pc = verifyEntry + 3430 := site1.pc
  have at' : fsV = fsU := site1.tls
  dsimp only at h2
  subst at_ at'
  obtain ⟨-, w, path2, pcW, tlsW, kept, same⟩ := nestedSize (f := f2) (r := g) (fs := fsV)
    (fixed.linked.work fixed.ses h2.work) room site1.frame small
    (h2.cells (268#64, 4, heldSize l) (by simp [nestCells]))
  rw [← same] at h2
  exact .code path2 (next w (site1.step path2 pcW tlsW kept) h2)

/-- The success exit after a short redeem script. -/
private theorem nestedAccept (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (doneCells keep 1 ++
      nestCells R dst l version new pl a cap') out cap rows out' cap' rows' [(new, pl)])
    (site : NestedSite fs R out stop out' (verifyEntry + 3443) u) (some : new ≠ 0)
    (few : pl < 2 ^ 64) (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 3443 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, kept, same⟩ := nestedExit (f := f)
    (fixed.linked.work fixed.ses h.work) room site.frame
    (h.cells (88#64, 4, R.flags) (by simp [nestCells, VerifyCall.cells])) clean
  have site1 := site.step path pcT tlsT kept
  obtain ⟨pcU, g, f', m', fs'⟩ := t
  dsimp only at pcT tlsT same
  subst pcT tlsT same
  obtain ⟨b0, b1, -⟩ := h.stackBounds
  obtain ⟨-, w, path2, pcW, tlsW, ⟨w4, w5, w15⟩, w0, w2, w12, same⟩ := acceptLoad (f := f')
    (r := g) (fs := fs') (fixed.linked.work fixed.ses h.work) room site1.frame b0 b1
  exact .code (path.trans path2) (leaveProgramAccept fixed (same.symm ▸ h.forget doneLeave) some
    few ⟨⟨pcW, tlsW, path2.direction.trans site1.direction, w4.trans site1.top,
      w5.trans site1.frame, w15.trans site1.err⟩, lowByte_eq w12 site1.low⟩ w0 w2 next)

/-- The success exit after a long redeem script. -/
private theorem nestedAcceptLong (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (doneCells keep 1 ++
      nestCells R dst l version new pl a cap') out cap rows out' cap' rows' [(new, pl), (dst, l)])
    (site : NestedSite fs R out stop out' (verifyEntry + 3697) u) (some : new ≠ 0)
    (few : pl < 2 ^ 64) (long : ¬l ≤ 28) (clean : R.flags &&& 256#64 = 0)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  refine nestedFree (o := 240#64) (d := dst) fixed doneBelow.1 (h.permTemp (.swap _ _ _)) site
    (by decide) (h.cells (240#64, 8, dst) (by simp [nestCells, long]))
    (fun linked top frame cell => heldFree linked room top frame cell) fun v site1 _ _ h1 => ?_
  obtain ⟨pc, r, f, m, fsU⟩ := v
  have at_ : pc = verifyEntry + 3709 := site1.pc
  have at' : fsU = fs := site1.tls
  dsimp only at h1
  subst at_ at'
  obtain ⟨-, t, path, pcT, tlsT, regs, same⟩ := heldJoin (f := f) (r := r) (fs := fsU)
    (fixed.linked.work fixed.ses h1.work)
  have site2 := site1.step path pcT tlsT fun j _ => regs j
  obtain ⟨pcU, g, f', m', fs'⟩ := t
  dsimp only at pcT tlsT same
  subst pcT tlsT same
  obtain ⟨b0, b1, -⟩ := h1.stackBounds
  obtain ⟨-, w, path2, pcW, tlsW, ⟨w4, w5, w15⟩, w12, w0, w2, same⟩ := heldExit (f := f')
    (r := g) (fs := fs') (fixed.linked.work fixed.ses h1.work) room site2.frame
    (h1.cells (88#64, 4, R.flags) (by simp [nestCells, VerifyCall.cells])) clean b0 b1
  have dfW := path2.direction.trans site2.direction
  obtain ⟨pcX, g2, f2, m2, fs2⟩ := w
  dsimp only at pcW tlsW same w4 w5 w15 w12 w0 w2
  subst pcW tlsW same
  obtain ⟨-, y, path3, pcY, tlsY, ⟨y4, y5, y15⟩, y0, y2, y12, same⟩ := witnessUsed (f := f2)
    (r := g2) (fs := fs2) (fixed.linked.work fixed.ses h1.work) room (w5.trans site2.frame)
    (h1.cells (8#64, 1, 1) (by simp))
  exact .code (path.trans (path2.trans path3)) (leaveProgramAccept fixed
    (same.symm ▸ h1.forget doneLeave) some few ⟨⟨pcY, tlsY, path3.direction.trans dfW,
      y4.trans (w4.trans site2.top), y5.trans (w5.trans site2.frame),
      y15.trans (w15.trans site2.err)⟩, lowByte_eq (y12.trans w12) site2.low⟩ (y0.trans w0)
      (y2.trans w2) next)

/-- From the end of a successful redeem script to the return, for a redeem
script that is a witness program. -/
theorem afterNested (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base) (flagsWord : (R.flags.truncate 32).zeroExtend 64 = R.flags)
    (plain : R.flags &&& 64#64 = 0) (clean : R.flags &&& 256#64 = 0)
    (on : witnessFlag R.flags ≠ 0)
    (some : Script.witnessProgram? code = some (version, program))
    (runs : R.sigCode = Script.pushEncoding code →
      Witness.ProgramRuns p H lib S base fs version true program R.flags R.checker R.witness need
        verdict)
    (h : HeldStage H S base start R mine (k + need + 3) u.mem dst code.length out cap rows out'
      cap' rows' (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (two : R.sigCode = Script.pushEncoding code → ∃ a b, rows = [a, b])
    (site : NestedSite fs R out (out + word (24 * rows.length)) out' (verifyEntry + 2760) u)
    (next : ∀ v, (if R.sigCode = Script.pushEncoding code then
        VerifyDone p H S base start fs R mine k (spendValue verdict) (spendStatus verdict) v
      else VerifyDone p H S base start fs R mine k 0 41 v) → Served p lib post v) :
    Served p lib post u := by
  have short := held.small
  have few := push_short code
  have word32 : version < 2 ^ 32 := by
    have := Spend.witnessVersion_le some
    omega
  obtain ⟨op, size, shape, four, le, -⟩ := program_parts some
  have small : program.length ≤ 40 := by
    rw [shape] at le
    simp only [List.length_cons] at le
    omega
  refine nestedFound fixed h held site on some fun v new siteV value nonzero bytes held h => ?_
  refine nestedVector fixed h siteV value held (by omega) (by omega) bytes fun c cp heap push => ?_
  refine nestedMatch fixed linked push short (by omega) fun w d c size ptr siteW kind far bytes h =>
    ?_
  by_cases same : R.sigCode = Script.pushEncoding code
  · rw [ite_eq_left same] at siteW
    simp only [same, ↓reduceIte] at next
    refine dropMatched fixed h siteW kind (by omega) (by omega) far bytes fun x siteX bytes h => ?_
    refine nestedProgram fixed linked flagsWord plain (runs same) word32 h small bytes siteX
      fun y siteY status h => ?_
    cases verdict with
    | error e =>
      exact nestedFailure fixed (h.forget fun v mem => List.mem_cons_of_mem _ mem) short nonzero
        (by omega) siteY (status e rfl) next
    | ok a =>
      obtain ⟨row, row', rfl⟩ := two same
      refine nestedCutAfter fixed linked h siteY short fun z siteZ h => ?_
      by_cases le : code.length ≤ 28
      · rw [ite_eq_left le] at siteZ
        rw [show heldBlocks dst code.length = [] from ite_eq_left le] at h
        exact nestedAccept fixed h siteZ nonzero (by omega) clean next
      · rw [ite_eq_right le] at siteZ
        rw [show heldBlocks dst code.length = [(dst, code.length)] from ite_eq_right le] at h
        exact nestedAcceptLong fixed h siteZ nonzero (by omega) le clean next
  · rw [ite_eq_right same] at siteW
    simp only [same, ↓reduceIte] at next
    exact dropOther fixed h siteW kind (by omega) far fun x siteX status h =>
      nestedFailure fixed (h.fewer (j := need)) short nonzero (by omega) siteX status next

end BtcLean.Impl.ISA.X86.ScriptHash
