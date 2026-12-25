import BtcLean.Impl.ISA.RV64.CoreScriptHashFailed

/-!
  # The end of VerifyScript after a successful redeem script on RV64

  Checked claims:
  * The block of the redeem script and both stacks are released, and the
    caller gets the verdict true.
  * If the caller gave a witness and the witness flag is set, the verdict is
    false with the reference status.
-/

namespace BtcLean.Impl.ISA.RV64.CoreScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {out out' dst : Word} {R : VerifyCall} {code : List UInt8}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' : List StackRow} {u : State}
  {post : State → Prop}

/-- Every callee keeps the registers. -/
private theorem endedOwn : ∀ v ∈ R.ended, v.1 ∈ CoreSha.saved ∨ v = (2, R.sp) := by
  simp [VerifyCall.ended, VerifyCall.held, VerifyCall.live, CoreSha.saved]

/-- The verdict is true. -/
private theorem acceptLast (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows' [])
    (site : VerifySite R.ended (verifyEntry + 988) u)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 988 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := acceptedVerdict (fixed.linked.work fixed.ses h.work)
    (fixed.frame.room fixed.ses) hold fixed.errSome fixed.errWrite h.copyBounds
  refine .code path (leaveCommon fixed (same.symm ▸ h.mark fixed 0#64 runAbove) heldLeave
    heldPlain ⟨pc, regs⟩ ?_ next)
  rw [same]
  exact (X86.StackReads.four ..).trans (by decide)

/-- Without the witness flag the verdict is true. -/
private theorem acceptPlain (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows'
      (heldBlocks dst l)) (small : l ≤ 520) (clean : R.flags &&& 256#64 = 0)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1548) u)
    (next : ∀ v, VerifyDone p H S base start R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1548 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := acceptedSize (dst := dst)
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold small clean
    (h.cells _ heldLength) fun long => h.cells _ (heldPointer long)
  refine .code path ?_
  rw [← same] at h
  by_cases le : l ≤ 28
  · rw [ite_eq_left le] at rest
    rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact acceptLast fixed h ⟨rest, regs⟩ next
  · rw [ite_eq_right le] at rest
    rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    obtain ⟨pc, link, arg⟩ := rest
    refine h.giveBack fixed runAbove ⟨pc, rfl, link, (endedRegs regs).1, fun _ _ => rfl⟩
      (by decide) arg fun v back _ h3 => ?_
    have regsV := backRegs regs back endedOwn
    obtain ⟨pcU, g, m1⟩ := v
    obtain rfl : pcU = verifyEntry + 984 := back.pc
    dsimp only at *
    obtain ⟨w, path3, pcW, regsW, same3⟩ := acceptedJoin (fixed.linked.work fixed.ses h3.work)
      regsV
    exact .code path3 (acceptLast fixed (same3.symm ▸ h3) ⟨pcW, regsW⟩ next)

/-- With the witness flag the redeem script is tested for a witness program.
It is not one. -/
private theorem acceptProgram (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (none : Script.witnessProgram? code = none)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1640) u)
    (next : ∀ v, VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1654) v →
      v.regs 10 = 0 →
      HeldStage H S base start R mine k v.mem dst code.length out cap rows out' cap' rows'
        (heldBlocks dst code.length) → Served p lib post v) : Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1640 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path, pcC, link, regsC, arg, -, -, same⟩ := heldCall
    (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses) hold
    (h.cells _ List.mem_cons_self)
  have h2 := h.first fixed (w := R.sp + 104#64) (runFree (by decide) (by decide))
  have held2 := held.slots h fixed (os := [(0#64, 8)]) (heap := storeLE 8 m R.sp (R.sp + 104#64))
    (by simpa [spots] using storeLE_changes) (by decide) (by decide)
  rw [← same] at h2 held2
  obtain ⟨pcU, rC, mC⟩ := c
  dsimp only at *
  subst pcC
  have at_ : R.sp = R.sp - word 96 + word 96 := (BitVec.sub_add_cancel ..).symm
  obtain ⟨room', seen⟩ := h2.leafReady fixed (low := 0) at_ (by decide) (by decide)
  have low := R.below (low := 0) at_ (by decide)
  simp only [BitVec.sub_zero, Nat.zero_add] at low
  have scratch := fixed.slot 18446744073709547520#64 4096 (by decide)
  obtain ⟨w, path2, siteW, valueW, keepW⟩ := programFalse (fixed.linked.work fixed.ses h2.work)
    room' ((triedRegs regsC).1.trans at_) link (by decide) arg seen
    (h2.heldAt (fun v mem => List.mem_cons_of_mem _ mem) fixed held2)
    ((show SlotsApart (18446744073709547520#64, 4096) (152#64, 32) by decide).spots.mono low)
    ((h2.heldAway held2.short scratch
      (show SlotsApart (18446744073709547520#64, 4096) (152#64, 28) by decide).spots).mono low)
    none
  change CallSite (R.sp - word 96 + word 96) _ _ _ at siteW
  rw [← at_] at siteW
  exact .code (path.trans path2) (next w ⟨siteW.pc, backRegs regsC siteW triedOwn⟩ valueW
    (h2.leaf fixed runAbove keepW (List.forall_mem_singleton.mpr low)))

/-- Then the witness must be empty. -/
private theorem acceptWitness (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows'
      (heldBlocks dst l)) (small : l ≤ 520) (clean : R.flags &&& 256#64 = 0)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1654) u)
    (value : u.regs 10 = 0)
    (accept : R.items = [] → ∀ v, VerifyDone p H S base start R mine k 1 0 v →
      Served p lib post v)
    (reject : R.items ≠ [] → ∀ v, VerifyDone p H S base start R mine k 0 42 v →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  have finish (v : State)
      (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 2026) v)
      (h : HeldStage H S base start R mine k v.mem dst l out cap rows out' cap' rows' []) :
      Served p lib post v := by
    obtain ⟨pcU, r, m⟩ := v
    obtain rfl : pcU = verifyEntry + 2026 := site.pc
    have hold := site.regs
    dsimp only at *
    obtain ⟨t, path, pc, regs, same⟩ := heldExit (fixed.linked.work fixed.ses h.work) hold clean
    rw [← same] at h
    obtain ⟨pcU, g, m1⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨names, trail, -⟩ := h.trail
    have gap : Clear R.ranges R.witness 16 :=
      Clear.apart (r := (R.witness, 16)) fixed.witnessClear
    have w0 := trail.keeps.read (fixed.witnessOwned.head 8 (by decide))
      (by simpa using gap.field 0 8 (by decide))
    have w1 := trail.keeps.read (fixed.witnessOwned.field 8 8 (by decide))
      (gap.field 8 8 (by decide))
    obtain ⟨w, path2, rest⟩ := witnessTest (fixed.linked.work fixed.ses h.work) room regs
      fixed.errSome fixed.errWrite (h.cells _ (heldTests _ List.mem_cons_self))
      fixed.witnessRead fixed.witnessEven w0 w1 h.copyBounds
    refine .code (path.trans path2) ?_
    by_cases empty : R.items = []
    · obtain ⟨pcW, regsW, same2⟩ := (ite_eq_left (fixed.witnessEmpty.mpr empty)).mp rest
      exact acceptLast fixed (same2.symm ▸ h) ⟨pcW, regsW⟩ (accept empty)
    · obtain ⟨pcW, regsW, same2⟩ :=
        (ite_eq_right (mt fixed.witnessEmpty.mp empty)).mp rest
      refine leaveCommon fixed (same2.symm ▸ h.mark fixed 42#64 runAbove) heldLeave
        heldPlain ⟨pcW, regsW⟩ ?_ (reject empty)
      rw [same2]
      exact (X86.StackReads.four ..).trans (by decide)
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1654 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, regs, same, rest⟩ := heldReturn (dst := dst)
    (fixed.linked.work fixed.ses h.work) room hold value small (h.cells _ heldLength)
    fun long => h.cells _ (heldPointer long)
  refine .code path ?_
  rw [← same] at h
  by_cases le : l ≤ 28
  · rw [ite_eq_left le] at rest
    rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact finish t ⟨rest, regs⟩ h
  · rw [ite_eq_right le] at rest
    rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    obtain ⟨pc, link, arg⟩ := rest
    refine h.giveBack fixed runAbove ⟨pc, rfl, link, (triedRegs regs).1, fun _ _ => rfl⟩
      (by decide) arg fun v back _ h3 => ?_
    exact finish v ⟨back.pc, backRegs regs back triedOwn⟩ h3

/-- The end after a true top element. -/
theorem afterSuccess (fixed : VerifyFixed p H lib S base start R)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (none : witnessFlag R.flags ≠ 0 → Script.witnessProgram? code = none)
    (clean : R.flags &&& 256#64 = 0)
    (site : VerifySite (R.ran out' rows'.length cap') (verifyEntry + 1544) u)
    (accept : witnessFlag R.flags = 0 ∨ R.items = [] → ∀ v,
      VerifyDone p H S base start R mine k 1 0 v → Served p lib post v)
    (reject : witnessFlag R.flags ≠ 0 → R.items ≠ [] → ∀ v,
      VerifyDone p H S base start R mine k 0 42 v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1544 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨t, path, pc, regs, same⟩ := acceptedFlag (fixed.linked.work fixed.ses h.work) hold
  refine .code path ?_
  rw [← same] at h held
  by_cases off : witnessFlag R.flags = 0
  · rw [ite_eq_left off] at pc
    exact acceptPlain fixed h held.small clean ⟨pc, regs⟩ (accept (.inl off))
  · rw [ite_eq_right off] at pc
    refine acceptProgram fixed h held (none off) ⟨pc, regs⟩ fun v site value h => ?_
    exact acceptWitness fixed h held.small clean site value (fun empty => accept (.inr empty))
      (reject off)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
