import BtcLean.Impl.ISA.RV64.CoreNestedCompare
import BtcLean.Impl.ISA.RV64.CoreWitnessLeave

/-!
  # The release of the push and of the redeem script on RV64

  Checked claims:
  * The push that VerifyScript has built goes back after a match and after a
    mismatch.
  * After a mismatch the status is the one for a nested program with another
    unlocking script.
  * The failure exit releases the redeem script, the program and both stacks,
    and returns false.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Linked Regs)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' dst new d size ptr status : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k l n pl version cap cap' c : Nat} {rows rows' : List StackRow}
  {program : List UInt8} {u : State} {post : State → Prop}

/-- The variables lie above the scratch space. -/
theorem lastAbove : Above (nestCells R dst l version new pl) :=
  nestAbove (extra := []) [] rfl (by decide)

/-- So do those after the comparison. -/
theorem matchedAbove : Above (matchedCells size ptr ++ nestCells R dst l version new pl) :=
  nestAbove [(212#64, 4), (184#64, 8)] rfl (by decide)

/-- Two of the variables are not needed any more. -/
private theorem matchedLess : ∀ v ∈ nestCells R dst l version new pl,
    v ∈ matchedCells size ptr ++ nestCells R dst l version new pl :=
  fun _ mem => List.mem_append_right _ mem

/-- After a match the push goes back. -/
theorem dropMatched (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (matchedCells size ptr ++
      nestCells R dst l version new program.length) out cap rows out' cap' rows'
      (scriptBlocks d c ++ (new, program.length) :: temp))
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1952) u)
    (kind : FieldSize size n c) (small : n ≤ 10000) (short : program.length ≤ 520)
    (far : c ≠ 0 → ptr = d)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (next : ∀ v, VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1960) v →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (nestCells R dst l version new program.length)
        out cap rows out' cap' rows' ((new, program.length) :: temp) → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1952 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := matchSize (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold small (h.cells (212#64, 4, size) (by simp)) kind
    fun some => (h.cells (184#64, 8, ptr) (by simp)).trans (far some)
  refine .code path ?_
  rw [← same] at h bytes
  by_cases none : c = 0
  · subst none
    rw [ite_eq_left rfl] at rest
    exact next t ⟨rest, regs⟩ bytes (h.forget matchedLess)
  · rw [ite_eq_right none] at rest
    rw [show scriptBlocks d c = [(d, c)] from ite_eq_right none] at h
    obtain ⟨pc, link, arg⟩ := rest
    refine h.giveBack fixed matchedAbove ⟨pc, rfl, link, (nestedRegs regs).1, fun _ _ => rfl⟩
      (by decide) arg fun v back keep h2 => ?_
    have bytes2 := (h.bytes fixed (.inr (List.mem_cons_of_mem _ List.mem_cons_self))
      (show program.length < 2 ^ 64 by omega) keep
      (List.forall_mem_singleton.mpr (h.firstApart List.mem_cons_self)) (by decide)
      (by decide)).trans bytes
    have regsV := backRegs regs back nestedOwn
    obtain ⟨pcU, g, m1⟩ := v
    obtain rfl : pcU = verifyEntry + 2046 := back.pc
    dsimp only at *
    obtain ⟨w, path2, pcW, regsW, same⟩ := matchJoin (fixed.linked.work fixed.ses h2.work) regsV
    rw [← same] at h2 bytes2
    exact .code path2 (next w ⟨pcW, regsW⟩ bytes2 (h2.forget matchedLess))

/-- After a mismatch the push goes back and the status is set. -/
theorem dropOther (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (matchedCells size ptr ++
      nestCells R dst l version new pl) out cap rows out' cap' rows' (scriptBlocks d c ++ temp))
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1834) u)
    (kind : FieldSize size n c) (small : n ≤ 10000) (far : c ≠ 0 → ptr = d)
    (next : ∀ v, VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1608) v →
      readLE v.mem R.err 4 = 41 →
      VerifyStage H S base start R mine k v.mem (nestCells R dst l version new pl) out cap rows
        out' cap' rows' temp → Served p lib post v) : Served p lib post u := by
  have finish (v : State)
      (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1852) v)
      (h : VerifyStage H S base start R mine k v.mem (matchedCells size ptr ++
        nestCells R dst l version new pl) out cap rows out' cap' rows' temp) :
      Served p lib post v := by
    obtain ⟨pcU, r, m⟩ := v
    obtain rfl : pcU = verifyEntry + 1852 := site.pc
    have hold := site.regs
    dsimp only at *
    obtain ⟨w, path, pcW, regsW, same⟩ := mismatchStatus (fixed.linked.work fixed.ses h.work)
      hold fixed.errSome fixed.errWrite
    refine .code path (next w ⟨pcW, regsW⟩ ?_
      (same.symm ▸ (h.mark fixed 41#64 matchedAbove).forget matchedLess))
    rw [same]
    exact status_stored (by decide) _
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1834 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := mismatchSize (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold small (h.cells (212#64, 4, size) (by simp)) kind
    fun some => (h.cells (184#64, 8, ptr) (by simp)).trans (far some)
  refine .code path ?_
  rw [← same] at h
  by_cases none : c = 0
  · subst none
    rw [ite_eq_left rfl] at rest
    exact finish t ⟨rest, regs⟩ h
  · rw [ite_eq_right none] at rest
    rw [show scriptBlocks d c = [(d, c)] from ite_eq_right none] at h
    obtain ⟨pc, link, arg⟩ := rest
    exact h.giveBack fixed matchedAbove ⟨pc, rfl, link, (nestedRegs regs).1, fun _ _ => rfl⟩
      (by decide) arg fun v back _ h2 => finish v ⟨back.pc, backRegs regs back nestedOwn⟩ h2

/-- The common exit needs some of the variables. -/
theorem nestLeave : ∀ v ∈ programCells R new pl, v ∈ nestCells R dst l version new pl := by
  intro v mem
  simp only [programCells, nestCells, List.mem_append, List.mem_cons] at mem ⊢
  tauto

/-- The verdict false after the release of the redeem script. -/
private theorem nestedLast (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (nestCells R dst l version new pl) out cap rows
      out' cap' rows' [(new, pl)]) (some : new ≠ 0) (few : pl < 2 ^ 64)
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 932) u)
    (code : readLE u.mem R.err 4 = status)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 status v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 932 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := nestedVerdict (fixed.linked.work fixed.ses h.work) hold
  exact .code path (leaveProgram fixed (same.symm ▸ h.forget nestLeave) some few ⟨pc, regs⟩
    (same ▸ code) next)

/-- The exit after a failure. The status is set. -/
theorem nestedFailure (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (nestCells R dst l version new pl) out cap rows
      out' cap' rows' ((new, pl) :: heldBlocks dst l)) (small : l ≤ 520) (some : new ≠ 0)
    (few : pl < 2 ^ 64)
    (site : VerifySite (R.nesting out' rows'.length cap') (verifyEntry + 1608) u)
    (code : readLE u.mem R.err 4 = status)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 status v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1608 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := nestedSize (dst := dst)
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold small
    (h.cells (180#64, 4, heldSize l) (by simp [nestCells]))
    fun long => h.cells (152#64, 8, dst) (by simp [nestCells, long])
  refine .code path ?_
  rw [← same] at h code
  by_cases le : l ≤ 28
  · rw [ite_eq_left le] at rest
    rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact nestedLast fixed h some few ⟨rest, regs⟩ code next
  · rw [ite_eq_right le] at rest
    rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    obtain ⟨pc, link, arg⟩ := rest
    have h := h.permTemp (.swap _ _ _)
    refine h.giveBack fixed lastAbove ⟨pc, rfl, link, (nestedRegs regs).1, fun _ _ => rfl⟩
      (by decide) arg fun v back keep h2 => ?_
    have codeV : readLE v.mem R.err 4 = status :=
      (h.state.status fixed keep (by decide) (List.forall_mem_singleton.mpr
        (by simp [verifyBlocks]))).trans code
    have regsV := backRegs regs back nestedOwn
    obtain ⟨pcU, g, m1⟩ := v
    obtain rfl : pcU = verifyEntry + 1626 := back.pc
    dsimp only at *
    obtain ⟨w, path3, pcW, regsW, same3⟩ := nestedJoin (fixed.linked.work fixed.ses h2.work) regsV
    exact .code path3 (nestedLast fixed (same3.symm ▸ h2) some few ⟨pcW, regsW⟩ (same3 ▸ codeV)
      next)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
