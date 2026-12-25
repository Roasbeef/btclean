import BtcLean.Impl.ISA.RV64.CoreScriptHashPop

/-!
  # The end of VerifyScript after a failed redeem script on RV64

  Checked claims:
  * After a failure the block of the redeem script and both stacks are
    released, and the caller gets the verdict false with the status.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {code out out' dst : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' : List StackRow} {u : State}
  {post : State → Prop}

/-- The variables from the third call to the return. The first one points to
the script object. -/
def runCells (R : VerifyCall) (dst : Word) (l : Nat) : List (Word × Nat × Word) :=
  (8#64, 8, R.sp + 152#64) :: heldCells R dst l

/-- The state after the redeem script has run. -/
abbrev HeldStage (H : Heap (Data p)) (S : Word × Nat) (base start : Memory) (R : VerifyCall)
    (mine : List (Word × Nat)) (k : Nat) (m : Memory) (dst : Word) (l : Nat) (out : Word)
    (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow)
    (temp : List (Word × Nat)) : Prop :=
  VerifyStage H S base start R mine k m (runCells R dst l) out cap rows out' cap' rows' temp

/-- The registers after the redeem script has run, for a copy of `n`
elements with the capacity `cap`. -/
abbrev VerifyCall.ran (R : VerifyCall) (out : Word) (n cap : Nat) : List (Nat × Word) :=
  R.tried out (out + word (24 * n)) (out + word (24 * cap))

/-- The variables lie above the scratch space. -/
theorem runAbove : Above (runCells R dst l) := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | mem
  · dsimp only
    decide
  · exact heldAbove z mem

/-- A slot that misses all of them. -/
theorem runFree {o : Word × Nat} (first : SlotsApart o (8#64, 8))
    (rest : ∀ z ∈ heldSlots, SlotsApart o z) :
    ∀ z ∈ cellSlots (runCells R dst l), SlotsApart o z :=
  List.forall_mem_cons.mpr ⟨first, fun z mem => rest z (heldSlots_all z mem)⟩

/-- A long script has a pointer variable. -/
theorem heldPointer (long : ¬l ≤ 28) : ((152#64 : Word), 8, dst) ∈ runCells R dst l := by
  simp [runCells, heldCells, placeCells, long]

/-- The size of the script is a variable. -/
theorem heldLength : ((180#64 : Word), 4, heldSize l) ∈ runCells R dst l := by
  simp [runCells, heldCells]

/-- The variables of the tests are still there. -/
theorem heldTests : ∀ v ∈ testCells R, v ∈ runCells R dst l := by
  intro v mem
  simp [runCells, heldCells, placeCells, mem]

/-- So are those of the return. -/
theorem heldLeave : ∀ v ∈ R.cells, v ∈ runCells R dst l := fun v mem =>
  heldTests v (by simp [testCells, mem])

/-- There is no witness program. -/
theorem heldPlain : ((104#64 : Word), 8, (0 : Word)) ∈ runCells R dst l :=
  heldTests _ (by simp [testCells])

/-- Every callee keeps the registers. -/
theorem triedOwn {x y z : Word} : ∀ v ∈ R.tried x y z, v.1 ∈ CoreSha.saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.tried, VerifyCall.held, VerifyCall.live, CoreSha.saved]

/-- The verdict false after the release of the script. -/
private theorem failedLast (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows' [])
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 932) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 932 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := failedVerdict (fixed.linked.work fixed.ses h.work) hold
  exact .code path (leaveCommon fixed (same.symm ▸ h) heldLeave heldPlain ⟨pc, regs⟩
    (same ▸ status) next)

/-- The verdict is false and the status is set. -/
theorem afterFailure (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows'
      (heldBlocks dst l)) (small : l ≤ 520)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1608) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1608 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := failedSize (dst := dst)
    (fixed.linked.work fixed.ses h.work) room hold small (h.cells _ heldLength)
    fun long => h.cells _ (heldPointer long)
  refine .code path ?_
  rw [← same] at h status
  by_cases le : l ≤ 28
  · rw [ite_eq_left le] at rest
    rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact failedLast fixed h ⟨rest, regs⟩ status next
  · rw [ite_eq_right le] at rest
    rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    obtain ⟨pc, link, arg⟩ := rest
    refine h.giveBack fixed runAbove ⟨pc, rfl, link, (triedRegs regs).1, fun _ _ => rfl⟩
      (by decide) arg fun v back keep h3 => ?_
    have statusV : readLE v.mem R.err 4 = code :=
      (h.state.status fixed keep (by decide) (List.forall_mem_singleton.mpr
        (by simp [verifyBlocks]))).trans status
    have regsV := backRegs regs back triedOwn
    obtain ⟨pcU, g, m1⟩ := v
    obtain rfl : pcU = verifyEntry + 1626 := back.pc
    dsimp only at *
    obtain ⟨w, path3, pcW, regsW, same3⟩ := failedJoin (fixed.linked.work fixed.ses h3.work) regsV
    exact .code path3 (failedLast fixed (same3.symm ▸ h3) ⟨pcW, regsW⟩ (same3 ▸ statusV) next)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
