import BtcLean.Impl.ISA.X86.ScriptHashFailed

/-!
  # The end of VerifyScript after a successful redeem script on x86-64

  Checked claims:
  * The block of the redeem script and both stacks are released, and the
    caller gets the verdict true.
  * If the caller gave a witness and the witness flag is set, the verdict is
    false with the reference status.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.Interpreter (Linked)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {fs out out' dst : Word} {R : VerifyCall} {code : List UInt8}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' : List StackRow} {u : State}
  {post : State → Prop}

/-- The redeem script goes back, and the code continues at `last`. -/
private theorem release (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows' [(dst, l)])
    (long : ¬l ≤ 28) {first back last : Word} (site : RunSite fs R first u)
    (user : back.toNat < 2 ^ 47)
    (free : ∀ {r f m}, Linked p m → r 4 = R.sp → r 5 = R.sp + 752#64 →
      readLE m (R.sp + 240#64) 8 = dst → CheckedArrives p ⟨first, r, f, m, fs⟩ (fun t =>
        Calling R.sp fs r m (HeapService.free).base back t ∧ t.regs 7 = dst))
    (join : ∀ {r f m}, Linked p m → CheckedArrives p ⟨back, r, f, m, fs⟩ (fun t =>
      t.pc = last ∧ t.fsBase = fs ∧ (∀ j, t.regs j = r j) ∧ t.mem = m))
    (next : ∀ v, RunSite fs R last v →
      HeldStage H S base start R mine k v.mem dst l out cap rows out' cap' rows' [] →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, c7⟩ := free (f := f) (fixed.linked.work fixed.ses h.work) r4 r5
    (h.cells _ (heldPointer long))
  refine .code path ((h.link fixed heldAbove call).giveBack fixed heldAbove call
    (path.direction.trans df) user c7 fun v site _ h3 => ?_)
  obtain ⟨pcV, r4V, keptV, tlsV, dfV⟩ := site
  rw [calleeSaved_all] at keptV
  obtain ⟨-, v5, v12, -, -, v15⟩ := keptV
  obtain ⟨pcW, g2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨-, w, path3, pcW, tlsW, regs, same⟩ := join (f := f2) (r := g2)
    (fixed.linked.work fixed.ses h3.work)
  exact .code path3 (next w ⟨⟨pcW, tlsW, path3.direction.trans dfV, (regs 4).trans r4V,
    (regs 5).trans (v5.trans r5), (regs 15).trans (v15.trans r15)⟩,
    lowByte_eq ((regs 12).trans v12) r12⟩ (same.symm ▸ h3))

/-- Without the witness flag the verdict is true. -/
private theorem acceptPlain (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows'
      (heldBlocks dst l)) (small : l ≤ 520) (clean : R.flags &&& 256#64 = 0)
    (site : RunSite fs R (verifyEntry + 2776) u)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have finish (v : State) (site : RunSite fs R (verifyEntry + 2789) v)
      (h : HeldStage H S base start R mine k v.mem dst l out cap rows out' cap' rows' []) :
      Served p lib post v := by
    obtain ⟨pc, r, f, m, fsU⟩ := v
    obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, same⟩ := acceptedExit (f := f) (fs := fsU)
      (fixed.linked.work fixed.ses h.work) room r5 (h.cells (88#64, 4, R.flags) (by
        simp [heldCells, placeCells, swapCells, ruleCells, VerifyCall.cells])) clean
    exact .code path (leaveLoad fixed (same.symm ▸ h.forget fun v mem => heldLeave v
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))) ⟨pcT, tlsT,
      path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩ (lowByte_eq t12 r12) next)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, same⟩ := acceptedSize (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r5 small (h.cells _ List.mem_cons_self)
  have site (pc : Word) (at_ : t.pc = pc) : RunSite fsU R pc t := ⟨⟨at_, tlsT,
    path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩, lowByte_eq t12 r12⟩
  refine .code path ?_
  by_cases le : l ≤ 28
  · rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact finish t (site _ (pcT.trans (ite_eq_left le))) (same.symm ▸ h)
  · rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    exact release fixed (same.symm ▸ h) le (site _ (pcT.trans (ite_eq_right le))) (by decide)
      (fun linked r4 r5 cell => acceptedFree linked room r4 r5 cell) acceptedJoin finish

/-- Stores to other slots keep the script. -/
theorem HeldScript.slots (held : HeldScript m R dst code)
    (h : HeldStage H S base start R mine k m dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length))
    (fixed : VerifyFixed p H lib S base start fs R) {os : List (Word × Nat)} {heap : Memory}
    (keep : Changes (spots R.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 68560#64).toNat + o.2 ≤ 69328)
    (gap : ∀ o ∈ os, ∀ z ∈ [((240#64 : Word), 28)], SlotsApart o z) :
    HeldScript heap R dst code := by
  have inside (r : Word × Nat) (mem : r ∈ spots R.sp os) : Part r S :=
    (R.slots fit r mem).trans fixed.frame.inside
  exact held.after h fixed (.changes keep fun r mem => h.work.owned ⟨S, List.mem_cons_self,
    inside r mem⟩) fun r mem => h.heldAway held.short (inside r mem)
      (spots_apart gap r mem _ (List.mem_singleton_self _))

/-- With the witness flag the redeem script is tested for a witness program.
It is not one. -/
private theorem acceptProgram (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (none : Script.witnessProgram? code = none) (site : RunSite fs R (verifyEntry + 2917) u)
    (next : ∀ v, RunSite fs R (verifyEntry + 3584) v →
      HeldStage H S base start R mine k v.mem dst code.length out cap rows out' cap' rows'
        (heldBlocks dst code.length) → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, c7⟩ := heldCall (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r4 r5
    (h.cells (24#64, 8, R.sp + 240#64) (by simp [heldCells, placeCells]))
  have h2 := h.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
    (by decide) (by decide) fun z mem =>
      (show ∀ z ∈ heldSlots, SlotsApart (16#64, 8) z by decide) z (heldSlots_all z mem)
  have h2' := h2.forget (news := heldCells R dst code.length out' rows'.length cap')
    fun v mem => List.mem_cons_of_mem _ mem
  have held2 := held.slots h fixed (os := [(16#64, 8)])
    (storeLE_changes (v := R.sp + 176#64)) (by decide) (by decide)
  have h3 := h2'.link fixed heldAbove call
  have held3 := held2.slots h2' fixed (linkChanges call) (by decide) (by decide)
  obtain ⟨room', top', link, away, canary, full, part⟩ := h3.leafReady fixed call rfl
    (o := 18446744073709551536#64) (n := 80) (by decide) (by decide) (by decide) (by decide)
  have kept' := call.kept
  have dfC := path.direction.trans df
  have inS := part.trans fixed.frame.inside
  obtain ⟨pcC, rC, fC, mC, fsC⟩ := c
  obtain ⟨pcE, tlsC, -, -, -⟩ := call
  dsimp only at *
  subst pcE tlsC
  obtain ⟨-, w, path2, pcW, tlsW, topW, keptW, valueW, keepW⟩ := programFalse (f := fC)
    (fixed.linked.work fixed.ses h3.work) room' top' c7 fixed.ses.tls away canary link
    (by decide) (h3.heldAt fixed held3)
    (show SlotsApart (18446744073709551536#64, 80) (240#64, 32) by decide).spots
    (h3.heldAway held3.short inS
      (show SlotsApart (18446744073709551536#64, 80) (240#64, 28) by decide).spots) none
  have h4 := h3.leaf fixed heldAbove (by decide) (by decide) keepW
  rw [calleeSaved_all] at keptW kept'
  obtain ⟨w3, w5, w12, w13, w14, w15⟩ := keptW
  obtain ⟨c3, c5, c12, c13, c14, c15⟩ := kept'
  have dfW := path2.direction.trans dfC
  obtain ⟨pcX, rW, fW, mW, fsW⟩ := w
  dsimp only at *
  subst pcW tlsW
  obtain ⟨-, x, path3, pcX, tlsX, ⟨x4, x5, x15⟩, x12, same⟩ := heldReturn (f := fW)
    (fs := fsW) (fixed.linked.work fixed.ses h4.work) room (w5.trans (c5.trans r5)) valueW
  exact .code (path.trans (path2.trans path3)) (next x ⟨⟨pcX, tlsX, path3.direction.trans dfW,
    x4.trans (topW.trans full), x5.trans (w5.trans (c5.trans r5)),
    x15.trans (w15.trans (c15.trans r15))⟩, lowByte_eq (x12.trans (w12.trans c12)) r12⟩
    (same.symm ▸ h4))

/-- Then the witness must be empty. -/
private theorem acceptWitness (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows'
      (heldBlocks dst l)) (small : l ≤ 520) (clean : R.flags &&& 256#64 = 0)
    (site : RunSite fs R (verifyEntry + 3584) u)
    (next : ∀ v, (R.items = [] → VerifyDone p H S base start fs R mine k 1 0 v) →
      (R.items ≠ [] → VerifyDone p H S base start fs R mine k 0 42 v) → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have finish (v : State) (site : RunSite fs R (verifyEntry + 3593) v)
      (h : HeldStage H S base start R mine k v.mem dst l out cap rows out' cap' rows' []) :
      Served p lib post v := by
    obtain ⟨pc, r, f, m, fsU⟩ := v
    obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
    dsimp only at *
    subst pcE tls
    obtain ⟨b0, b1, -⟩ := h.stackBounds
    obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, t0, t2, same⟩ := heldExit (f := f)
      (fs := fsU) (fixed.linked.work fixed.ses h.work) room r5 (h.cells (88#64, 4, R.flags) (by
        simp [heldCells, placeCells, swapCells, ruleCells, VerifyCall.cells])) clean b0 b1
    have dfT := path.direction.trans df
    obtain ⟨pcU, g, f', m', fs'⟩ := t
    dsimp only at *
    subst pcT tlsT same
    obtain ⟨names, trail, -⟩ := h.trail
    have gap : Clear R.ranges R.witness 16 :=
      Clear.apart (r := (R.witness, 16)) fixed.witnessClear
    have w0 := trail.keeps.read (fixed.witnessOwned.head 8 (by decide))
      (by simpa using gap.field 0 8 (by decide))
    have w1 := trail.keeps.read (fixed.witnessOwned.field 8 8 (by decide))
      (gap.field 8 8 (by decide))
    obtain ⟨-, w, path2, pcW, tlsW, ⟨w4, w5, w15⟩, x0, x2, w12, same⟩ := witnessTest (f := f')
      (fs := fs') (fixed.linked.work fixed.ses h.work) room (t5.trans r5)
      (h.cells (8#64, 1, 0) (by simp [heldCells, placeCells, swapCells, ruleCells]))
      (h.cells (80#64, 8, R.witness) (by
        simp [heldCells, placeCells, swapCells, ruleCells, VerifyCall.cells]))
      fixed.witnessRead w0 w1
    have late := h.forget fun v mem => heldLeave v
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
    refine .code (path.trans path2) ?_
    have site (pc : Word) (at_ : w.pc = pc) : VerifySite fs' R pc w := ⟨at_, tlsW,
      path2.direction.trans dfT, w4.trans (t4.trans r4), w5.trans (t5.trans r5),
      w15.trans (t15.trans r15)⟩
    by_cases empty : R.items = []
    · exact leaveAccept fixed (same.symm ▸ late)
        (site _ (pcW.trans (ite_eq_left (fixed.witnessEmpty.mpr empty)))) (x0.trans t0)
        (x2.trans t2) (lowByte_eq (w12.trans t12) r12) fun v done =>
          next v (fun _ => done) fun some => absurd empty some
    · exact leaveWitness fixed (same.symm ▸ late)
        (site _ (pcW.trans (ite_eq_right (mt fixed.witnessEmpty.mp empty)))) (x0.trans t0)
        (x2.trans t2) fun v done => next v (fun none => absurd none empty) fun _ => done
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, same⟩ := heldSizeTest (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r5 small (h.cells _ List.mem_cons_self)
  have site (pc : Word) (at_ : t.pc = pc) : RunSite fsU R pc t := ⟨⟨at_, tlsT,
    path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩, lowByte_eq t12 r12⟩
  refine .code path ?_
  by_cases le : l ≤ 28
  · rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact finish t (site _ (pcT.trans (ite_eq_left le))) (same.symm ▸ h)
  · rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    exact release fixed (same.symm ▸ h) le (site _ (pcT.trans (ite_eq_right le))) (by decide)
      (fun linked r4 r5 cell => heldFree linked room r4 r5 cell) heldJoin finish

/-- The end after a true top element. -/
theorem afterSuccess (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst code.length out cap rows out' cap' rows'
      (heldBlocks dst code.length)) (held : HeldScript u.mem R dst code)
    (none : witnessFlag R.flags ≠ 0 → Script.witnessProgram? code = none)
    (clean : R.flags &&& 256#64 = 0) (site : RunSite fs R (verifyEntry + 2760) u)
    (accept : witnessFlag R.flags = 0 ∨ R.items = [] → ∀ v,
      VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v)
    (reject : witnessFlag R.flags ≠ 0 → R.items ≠ [] → ∀ v,
      VerifyDone p H S base start fs R mine k 0 42 v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, same⟩ := acceptedFlag (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r5
    (h.cells (32#64, 4, witnessFlag R.flags) (by
      simp [heldCells, placeCells, swapCells, ruleCells]))
  have site (pc : Word) (at_ : t.pc = pc) : RunSite fsU R pc t := ⟨⟨at_, tlsT,
    path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩, lowByte_eq t12 r12⟩
  refine .code path ?_
  by_cases off : witnessFlag R.flags = 0
  · exact acceptPlain fixed (same.symm ▸ h) held.small clean
      (site _ (pcT.trans (ite_eq_left off))) (accept (.inl off))
  · refine acceptProgram fixed (same.symm ▸ h) (same.symm ▸ held) (none off)
      (site _ (pcT.trans (ite_eq_right off))) fun v site h => ?_
    refine acceptWitness fixed h held.small clean site fun v one two => ?_
    by_cases empty : R.items = []
    · exact accept (.inr empty) v (one empty)
    · exact reject off empty v (two empty)

end BtcLean.Impl.ISA.X86.ScriptHash
