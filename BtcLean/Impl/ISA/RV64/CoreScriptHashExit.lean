import BtcLean.Impl.ISA.RV64.CoreScriptHashClose
import BtcLean.Impl.ISA.RV64.CoreScriptHashEnter

/-!
  # The common exit of VerifyScript on RV64

  Checked claims:
  * From the common exit the function releases all of its storage and returns.
  * The caller gets the verdict and the status that were set before.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreEval (Regs)
open CoreSpend hiding Linked

/-- The state of the caller after VerifyScript. -/
structure VerifyDone (p : Permissions) (H : Heap (Data p)) (S : Word × Nat)
    (base start : Memory) (R : VerifyCall) (mine : List (Word × Nat)) (k : Nat)
    (value code : Word) (v : State) : Prop where
  /-- The return. -/
  site : CallSite (R.sp + 720#64) R.g R.back v
  /-- The return value. -/
  value : v.regs 10 = value
  /-- The status word. -/
  status : readLE v.mem R.err 4 = code
  /-- The storage. -/
  work : HeapWork H S base v.mem mine k
  /-- The changes since the entry. -/
  trail : ∃ news, HeapTrail H R.ranges start v.mem news

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {code value out out' : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- The epilogue in terms of the caller's state. -/
private theorem leave (fixed : VerifyFixed p H lib S base start R)
    (h : ReleaseState H S base start R mine k u.mem vals (0, 0) 0 [] (0, 0) [] code)
    (cells : ∀ v ∈ R.cells, v ∈ vals)
    (site : VerifySite (R.closed value) (verifyEntry + 472) u)
    (next : ∀ v, VerifyDone p H S base start R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.state.work
  have seen := fixed.frame.seen fixed.ses h.state.work
  rw [fixed.guard] at seen
  have own : Cells u.mem R.sp R.cells := fun v mem => h.state.cells v (cells v mem)
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨t, path, siteT, valueT, memT⟩ := verifyFrame linked (fixed.frame.room fixed.ses) hold
    seen own fixed.even
  obtain ⟨news, trail, -⟩ := h.state.trail
  exact .code path (next t ⟨siteT, valueT, memT.symm ▸ h.status, memT.symm ▸ h.state.work,
    news, memT.symm ▸ trail⟩)

/-- The variables at the common exit. -/
def closeCells (R : VerifyCall) (out : Word) (n cap : Nat) : List (Word × Nat × Word) :=
  R.cells ++ [(56#64, 8, out), (64#64, 8, out + word (24 * n)), (72#64, 8, out + word (24 * cap))]

/-- They lie above the scratch space. -/
private theorem closeAbove {n : Nat} : Above (closeCells R out n cap) := by
  have slots : cellSlots (closeCells R out n cap) = cellSlots R.cells ++
    [(56#64, 8), (64#64, 8), (72#64, 8)] := by simp [closeCells, cellSlots]
  unfold Above
  rw [slots, cells_slots]
  decide

/-- The header of the stack belongs to the variables. -/
private theorem closing
    (h : VerifyStage H S base start R mine k m R.cells out cap rows out' cap' rows' []) :
    Cells m R.sp (closeCells R out rows.length cap) := by
  have last := h.stack.last
  have stop := h.stack.stop
  rw [BitVec.add_assoc] at last stop
  intro v mem
  simp only [closeCells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with mem | rfl | rfl | rfl
  · exact h.cells v mem
  · exact h.stack.first
  · exact last
  · exact stop

/-- The two orders of the blocks. -/
private theorem order : (verifyBlocks out cap rows out' cap' rows' []).Perm
    (releaseBlocks (out', 24 * cap') rows' (out, 24 * cap) rows) := by
  simp only [verifyBlocks, releaseBlocks, stackBlocks, List.append_nil]
  refine List.perm_append_comm.trans ?_
  exact (List.perm_append_comm.append_right _).trans (by rw [List.append_assoc])

/-- From the common exit with both stacks back to the caller. -/
theorem verifyExit (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem R.cells out cap rows out' cap' rows' [])
    (site : VerifySite (R.leaving out' (out' + word (24 * rows'.length))
      (out' + word (24 * cap')) value) (verifyEntry + 380) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have small := h.stack.small
  have small' := h.copy.small
  have fits := h.stack.fits
  have fits' := h.copy.fits
  have state : ReleaseState H S base start R mine k u.mem (closeCells R out rows.length cap)
      (out', 24 * cap') out' rows' (out, 24 * cap) rows code := by
    refine ⟨⟨closing h, (h.state.perm order).work, (h.state.perm order).trail⟩, h.copy.rows,
      .head (by omega), by dsimp only; omega, h.stack.rows, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, ?_, ?_, status⟩
    · exact (by simp : 24 * cap' = 0 ↔ cap' = 0).trans h.copy.null
    · exact (by simp : 24 * cap = 0 ↔ cap = 0).trans h.stack.null
  refine closeCopy fixed state closeAbove h.copyEven site fun v site h' => ?_
  exact closeStack fixed h' closeAbove h.even (by simp [closeCells]) (by simp [closeCells])
    (by simp [closeCells]) site fun v site h => leave fixed h
      (fun v mem => List.mem_append_left _ mem) site next

/-- The exit after a failed unlocking script, where there is no copy. -/
theorem verifyExitFirst (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem R.cells out cap rows 0 0 [] [])
    (site : VerifySite (R.closed value) (verifyEntry + 424) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have small := h.stack.small
  have fits := h.stack.fits
  have order' : (verifyBlocks out cap rows 0 0 [] []).Perm
      (releaseBlocks (out, 24 * cap) rows (0, 0) []) :=
    order.trans (by simp [releaseBlocks, rowBlocks, scriptBlocks, List.perm_append_comm])
  have state : ReleaseState H S base start R mine k u.mem (closeCells R out rows.length cap)
      (out, 24 * cap) out rows (0, 0) [] code := by
    refine ⟨⟨closing h, (h.state.perm order').work, (h.state.perm order').trail⟩, h.stack.rows,
      .head (by omega), by dsimp only; omega, fun i lt => absurd lt (Nat.not_lt_zero _), le_rfl,
      by dsimp only; omega, by decide, ?_, by simp, status⟩
    exact (by simp : 24 * cap = 0 ↔ cap = 0).trans h.stack.null
  exact closeStack fixed state closeAbove h.even (by simp [closeCells]) (by simp [closeCells])
    (by simp [closeCells]) site fun v site h => leave fixed h
      (fun v mem => List.mem_append_left _ mem) site next

end BtcLean.Impl.ISA.RV64.CoreScriptHash
