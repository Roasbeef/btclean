import BtcLean.Impl.ISA.RV64.CoreScriptHashEnter
import BtcLean.Impl.ISA.RV64.CoreScriptHashPut

/-!
  # From the locking script to the redeem script on RV64

  Checked claims:
  * If the locking script is a script hash, VerifyScript goes on with the
    push-only test. Both stacks are unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open CoreEval (Regs)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- The variables after the copy of the stack. -/
def mainCells (R : VerifyCall) : List (Word × Nat × Word) := (8#64, 8, 1) :: R.cells

/-- The variables after the tests of the locking script. -/
def testCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (16#64, 8, 0) :: (104#64, 8, 0) :: R.cells

/-- They lie above the scratch space. -/
theorem mainAbove : Above (mainCells R) := by
  have slots : cellSlots (mainCells R) = (8#64, 8) :: cellSlots R.cells := rfl
  unfold Above
  rw [slots, cells_slots]
  decide

/-- The slots of the variables after the tests. -/
theorem test_slots : cellSlots (testCells R) = [((16#64 : Word), 8), (104#64, 8), (600#64, 8),
    (616#64, 8), (624#64, 8), (632#64, 8), (640#64, 8), (648#64, 8), (656#64, 8), (664#64, 8),
    (672#64, 8), (680#64, 8), (688#64, 8), (696#64, 8), (704#64, 8), (712#64, 8)] := rfl

/-- So do these. -/
theorem testAbove : Above (testCells R) := by
  unfold Above
  rw [test_slots]
  decide

/-- The variables during the tests. -/
private abbrev flagCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (104#64, 8, 0) :: mainCells R

/-- Their slots. -/
private theorem flag_slots : cellSlots (flagCells R) = (104#64, 8) :: (8#64, 8) ::
    cellSlots R.cells := rfl

/-- They lie above the scratch space. -/
private theorem flagAbove : Above (flagCells R) := by
  unfold Above
  rw [flag_slots, cells_slots]
  decide

/-- The slot of the first argument is not in use. -/
private theorem firstFree : ∀ z ∈ cellSlots (flagCells R), SlotsApart (0#64, 8) z := by
  rw [flag_slots, cells_slots]
  decide

/-- The same after the tests. -/
theorem testFree : ∀ z ∈ cellSlots (testCells R), SlotsApart (0#64, 8) z := by
  rw [test_slots]
  decide

/-- The common part of both paths to the test for a script hash. -/
private theorem hadStage
    (h : VerifyStage H S base start R mine k m (flagCells R) out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) :
    VerifyStage H S base start R mine k (storeLE 8 m (R.sp + 16#64) 0) (testCells R) out cap rows
      out' cap' rows' temp :=
  (h.put fixed 16#64 8 (fun m a => X86.StackReads.eight ..) (by decide) (by decide) (by
    rw [flag_slots, cells_slots]
    decide)).forget (by simp [testCells, mainCells]; tauto)

/-- A store to the first slot of the frame. -/
theorem VerifyStage.first
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R) {w : Word}
    (away : ∀ z ∈ cellSlots vals, SlotsApart (0#64, 8) z) :
    VerifyStage H S base start R mine k (storeLE 8 m R.sp w) vals out cap rows out' cap'
      rows' temp := by
  have := h.spill fixed 0#64 8 (w := w) (by decide) (by decide) away
  rwa [BitVec.add_zero] at this

/-- The locking script is not a witness program. -/
theorem afterProgram (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (mainCells R) out cap rows out' cap' rows' temp)
    (site : VerifySite R.tested (verifyEntry + 646) u)
    (none : witnessFlag R.flags ≠ 0 → Script.witnessProgram? R.lockCode = none)
    (next : ∀ v, VerifySite R.ruled (verifyEntry + 878) v →
      VerifyStage H S base start R mine k v.mem (testCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 646 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pcT, regsT, keep, cells⟩ := testStart (fixed.linked.work fixed.ses h.work) room
    hold
  have h1 := h.changes (news := flagCells R) fixed keep (by decide) (by decide)
    (List.forall_mem_cons.mpr ⟨cells _ (List.mem_singleton_self _), h.cells.changes keep
      (spots_apart (by
        have slots : cellSlots (mainCells R) = (8#64, 8) :: cellSlots R.cells := rfl
        rw [slots, cells_slots]
        decide))⟩)
  have hash := h1.cells (8#64, 8, 1) (by simp [mainCells])
  refine .code path ?_
  obtain ⟨pcV, g, m1⟩ := t
  dsimp only at *
  by_cases off : witnessFlag R.flags = 0
  · rw [ite_eq_left off] at pcT
    subst pcT
    obtain ⟨w, path', pcW, regsW, same⟩ := testPlain (fixed.linked.work fixed.ses h1.work) room
      regsT hash
    exact .code path' (next w ⟨pcW, regsW⟩ (same.symm ▸ hadStage h1 fixed))
  · rw [ite_eq_right off] at pcT
    subst pcT
    obtain ⟨c, path', pcC, link, regsC, arg, -, -, same⟩ := programCall
      (fixed.linked.work fixed.ses h1.work) room regsT
    have h2 := h1.first fixed (w := R.sp + 104#64) firstFree
    rw [← same] at h2
    obtain ⟨pcU, rC, mC⟩ := c
    dsimp only at *
    subst pcC
    have at_ : R.sp = R.sp - word 96 + word 96 := (BitVec.sub_add_cancel ..).symm
    obtain ⟨room', seen⟩ := h2.leafReady fixed (low := 0) at_ (by decide) (by decide)
    obtain ⟨obj, bytes⟩ := fixed.lock.below (low := 0) at_ (by decide)
    have low := R.below (low := 0) at_ (by decide)
    simp only [BitVec.sub_zero, Nat.zero_add] at obj bytes low
    obtain ⟨news, trail, -⟩ := h2.trail
    obtain ⟨w, path2, siteW, valueW, keepW⟩ := programFalse (fixed.linked.work fixed.ses h2.work)
      room' ((mainRegs (ruledRegs regsC)).1.trans at_) link (by decide) arg seen
      (fixed.lock.now trail) obj bytes (none off)
    change CallSite (R.sp - word 96 + word 96) _ _ _ at siteW
    rw [← at_] at siteW
    have h3 := h2.leaf fixed flagAbove keepW (List.forall_mem_singleton.mpr low)
    have regsW := backRegs regsC siteW ruledOwn
    obtain ⟨pcU, rW, mW⟩ := w
    obtain rfl : pcU = verifyEntry + 1062 := siteW.pc
    dsimp only at *
    obtain ⟨x, path3, pcX, regsX, same⟩ := programReturn (fixed.linked.work fixed.ses h3.work)
      room regsW valueW (h3.cells (8#64, 8, 1) (by simp [mainCells]))
    exact .code (path'.trans (path2.trans path3)) (next x ⟨pcX, regsX⟩
      (same.symm ▸ hadStage h3 fixed))

/-- VerifyScript asks whether the locking script is a script hash. -/
theorem askHash (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' temp)
    (above : Above vals) (free : ∀ z ∈ cellSlots vals, SlotsApart (0#64, 8) z)
    (site : VerifySite R.ruled (verifyEntry + 878) u)
    (next : ∀ v, VerifySite R.ruled (verifyEntry + 888) v →
      v.regs 10 = (if Script.isPayToScriptHash R.lockCode then 1 else 0) →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 878 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path', pcC, link, regsC, arg, same⟩ := hashCall
    (fixed.linked.work fixed.ses h.work) room hold
  have h2 := h.first fixed (w := R.sp + 104#64) free
  rw [← same] at h2
  obtain ⟨pcU, rC, mC⟩ := c
  dsimp only at *
  subst pcC
  have at_ : R.sp = R.sp - word 32 + word 32 := (BitVec.sub_add_cancel ..).symm
  obtain ⟨room', seen⟩ := h2.leafReady fixed (low := 0) at_ (by decide) (by decide)
  obtain ⟨obj, bytes⟩ := fixed.lock.below (low := 0) at_ (by decide)
  have low := R.below (low := 0) at_ (by decide)
  simp only [BitVec.sub_zero, Nat.zero_add] at obj bytes low
  obtain ⟨news, trail, -⟩ := h2.trail
  obtain ⟨w, path2, siteW, valueW, keepW⟩ := hashTest (fixed.linked.work fixed.ses h2.work)
    room' ((mainRegs (ruledRegs regsC)).1.trans at_) link (by decide) arg seen
    (fixed.lock.now trail) obj bytes
  change CallSite (R.sp - word 32 + word 32) _ _ _ at siteW
  rw [← at_] at siteW
  exact .code (path'.trans path2) (next w ⟨siteW.pc, backRegs regsC siteW ruledOwn⟩ valueW
    (h2.leaf fixed above keepW (List.forall_mem_singleton.mpr low)))

/-- The locking script is a script hash. -/
theorem afterHash (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' temp)
    (site : VerifySite R.ruled (verifyEntry + 878) u)
    (hash : Script.isPayToScriptHash R.lockCode = true)
    (next : ∀ v, VerifySite R.ruled (verifyEntry + 1162) v →
      VerifyStage H S base start R mine k v.mem (testCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  refine askHash fixed h testAbove testFree site fun w siteW valueW h3 => ?_
  rw [hash, ite_eq_left rfl] at valueW
  obtain ⟨pcU, rW, mW⟩ := w
  obtain rfl : pcU = verifyEntry + 888 := siteW.pc
  dsimp only at *
  obtain ⟨x, path3, pcX, regsX, same⟩ := hashReturn (fixed.linked.work fixed.ses h3.work)
    siteW.regs valueW
  exact .code path3 (next x ⟨pcX, regsX⟩ (same.symm ▸ h3))

end BtcLean.Impl.ISA.RV64.CoreScriptHash
