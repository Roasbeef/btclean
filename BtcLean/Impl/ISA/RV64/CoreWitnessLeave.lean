import BtcLean.Impl.ISA.RV64.CoreScriptHashFailed
import BtcLean.Impl.ISA.RV64.CoreWitnessBranchCode

/-!
  # VerifyScript leaves with a witness program on RV64

  If the locking script or the redeem script was a witness program, its bytes
  are in a block of their own. All exits give this block back before they
  release the two stacks.

  Checked claims:
  * The verdict and the status survive the release of the program.
  * The success exit sets the status to zero.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {code value out out' new : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop}

/-- The variables that the exits need if there is a witness program. -/
def programCells (R : VerifyCall) (new : Word) (l : Nat) : List (Word × Nat × Word) :=
  (104#64, 8, new) :: (120#64, 8, new + word l) :: R.cells

/-- Their slots. -/
theorem program_slots : cellSlots (programCells R new l) =
    (104#64, 8) :: (120#64, 8) :: cellSlots R.cells := rfl

/-- They lie above the scratch space. -/
theorem programAbove : Above (programCells R new l) := by
  unfold Above
  rw [program_slots, cells_slots]
  decide

/-- The registers at the common exit with the bounds of the copy. -/
abbrev VerifyCall.exiting (R : VerifyCall) (out : Word) (n cap : Nat) (value : Word) :
    List (Nat × Word) := R.closing out (out + word (24 * n)) (out + word (24 * cap)) value

/-- Every callee keeps them. -/
private theorem exitingOwn {n : Nat} : ∀ v ∈ R.exiting out n cap value,
    v.1 ∈ CoreSha.saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.exiting, VerifyCall.closing, VerifyCall.held, VerifyCall.live, CoreSha.saved]

/-- The common exit releases the program and then the two stacks. -/
theorem leaveProgram (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite (R.exiting out' rows'.length cap' value) (verifyEntry + 934) u)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 934 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path, pc, link, regs, arg, count, same⟩ := programFree
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold some
    (h.cells (104#64, 8, new) (by simp [programCells]))
    (h.cells (120#64, 8, new + word l) (by simp [programCells]))
  refine .code path ?_
  rw [← same] at h status
  have top : c.regs 2 = R.sp := regs (2, R.sp) (by
    simp [VerifyCall.closing, VerifyCall.held, VerifyCall.live])
  refine h.destroy fixed programAbove ⟨pc, rfl, link, top, fun _ _ => rfl⟩ (by decide) arg count
    small fun v back keep h3 => ?_
  have statusV : readLE v.mem R.err 4 = code := (h.state.status fixed keep (by decide)
    (List.forall_mem_singleton.mpr (by simp [verifyBlocks]))).trans status
  have regsV := backRegs regs back exitingOwn
  obtain ⟨pcU, g, m1⟩ := v
  obtain rfl : pcU = verifyEntry + 950 := back.pc
  dsimp only at *
  obtain ⟨w, path3, pcW, regsW, same3⟩ := commonLast (fixed.linked.work fixed.ses h3.work) regsV
  exact .code path3 (verifyExit fixed (same3.symm ▸ h3.forget (by simp [programCells]; tauto))
    ⟨pcW, regsW⟩ (same3 ▸ statusV) next)

/-- A small status is stored as it is. -/
theorem status_stored {w : Word} (low : (w.truncate 32).zeroExtend 64 = w) (a : Word) :
    readLE (storeLE 4 m a w) a 4 = w := (X86.StackReads.four ..).trans low

/-- The success exit. -/
theorem leaveProgramAccept (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite R.ended (verifyEntry + 988) u)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 988 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := acceptedVerdict (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold fixed.errSome fixed.errWrite h.copyBounds
  exact .code path (leaveProgram fixed (same.symm ▸ h.mark fixed 0#64 programAbove) some small
    ⟨pc, regs⟩ (by
      rw [same]
      exact status_stored (by decide) _) next)

/-- The exit after an unlocking script that is not empty. -/
theorem leaveMalleated (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite R.ruled (verifyEntry + 1080) u)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 40 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1080 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := malleatedExit (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold fixed.errSome fixed.errWrite h.copyBounds
  exact .code path (leaveProgram fixed (same.symm ▸ h.mark fixed 40#64 programAbove) some small
    ⟨pc, regs⟩ (by
      rw [same]
      exact status_stored (by decide) _) next)

/-- A store to a slot keeps the status word. -/
theorem VerifyFixed.statusPut (fixed : VerifyFixed p H lib S base start R) (o w : Word) (n : Nat)
    (fit : (o + 68496#64).toNat + n ≤ 69216) :
    readLE (storeLE n m (R.sp + o) w) R.err 4 = readLE m R.err 4 :=
  storeLE_changes.read (.single (fixed.errApart.mono (R.slot o n fit)).reads)

/-- The exit after a witness program that has failed. The status is set. -/
theorem leaveProgramFailed (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite R.ruled (verifyEntry + 1214) u) (value : u.regs 10 = 0)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have h1 := h.spill fixed 16#64 8 (w := 0) (by decide) (by decide) (by
    rw [program_slots, cells_slots]
    decide)
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1214 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := witnessFailed (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold value h.copyBounds
  exact .code path (leaveProgram fixed (same.symm ▸ h1) some small ⟨pc, regs⟩ (by
    rw [same, fixed.statusPut _ _ _ (by decide)]
    exact status) next)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
