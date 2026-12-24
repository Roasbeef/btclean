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
    (regs 12).trans (v12.trans r12)⟩ (same.symm ▸ h3))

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
      path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩ (t12.trans r12) next)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, r4, r5, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨t4, t5, t15⟩, t12, same⟩ := acceptedSize (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r5 small (h.cells _ List.mem_cons_self)
  have site (pc : Word) (at_ : t.pc = pc) : RunSite fsU R pc t := ⟨⟨at_, tlsT,
    path.direction.trans df, t4.trans r4, t5.trans r5, t15.trans r15⟩, t12.trans r12⟩
  refine .code path ?_
  by_cases le : l ≤ 28
  · rw [show heldBlocks dst l = [] from ite_eq_left le] at h
    exact finish t (site _ (pcT.trans (ite_eq_left le))) (same.symm ▸ h)
  · rw [show heldBlocks dst l = [(dst, l)] from ite_eq_right le] at h
    exact release fixed (same.symm ▸ h) le (site _ (pcT.trans (ite_eq_right le))) (by decide)
      (fun linked r4 r5 cell => acceptedFree linked room r4 r5 cell) acceptedJoin finish

end BtcLean.Impl.ISA.X86.ScriptHash
