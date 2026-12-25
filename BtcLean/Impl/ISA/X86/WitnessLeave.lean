import BtcLean.Impl.ISA.X86.ScriptHashFailed
import BtcLean.Impl.ISA.X86.WitnessBranchCode

/-!
  # VerifyScript leaves with a witness program on x86-64

  If the locking script or the redeem script was a witness program, its bytes
  are in a block of their own. All exits give this block back before they
  release the two stacks.

  Checked claims:
  * The verdict and the status survive the release of the program.
  * The success exit sets the status to zero.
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
  {base start m : Memory} {fs code value out out' new : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' : List StackRow}
  {u : State} {post : State → Prop}

/-- The variables that the exits need if there is a witness program. -/
def programCells (R : VerifyCall) (new : Word) (l : Nat) : List (Word × Nat × Word) :=
  (176#64, 8, new) :: (192#64, 8, new + word l) :: R.exits

/-- Their slots. -/
theorem program_slots : cellSlots (programCells R new l) = [((176#64 : Word), 8), (192#64, 8),
    (696#64, 8), (712#64, 8), (720#64, 8), (728#64, 8), (736#64, 8), (744#64, 8), (752#64, 8),
    (760#64, 8)] := rfl

/-- The variables at the common exit. -/
def finalCells (R : VerifyCall) (new : Word) (l : Nat) (out' : Word) (n' cap' : Nat) :
    List (Word × Nat × Word) :=
  (40#64, 8, out' + word (24 * cap')) :: (56#64, 8, out' + word (24 * n')) :: programCells R new l

/-- Their slots. -/
theorem final_slots {n' : Nat} : cellSlots (finalCells R new l out' n' cap') =
    (40#64, 8) :: (56#64, 8) :: cellSlots (programCells R new l) := rfl

/-- They lie above the scratch space. -/
theorem finalAbove {n' : Nat} : Above (finalCells R new l out' n' cap') := by
  unfold Above
  rw [final_slots, program_slots]
  decide

/-- They lie in the frame. -/
theorem finalFit {n' : Nat} : ∀ o ∈ cellSlots (finalCells R new l out' n' cap'),
    (o.1 + 68560#64).toNat + o.2 ≤ 69328 := fun o mem => (finalAbove o mem).2.2

/-- The common exit releases the program and then the two stacks. -/
theorem leaveProgram (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (finalCells R new l out' rows'.length cap') out
      cap rows out' cap' rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : CloseSite fs R value out (out + word (24 * rows.length)) (verifyEntry + 1088) u)
    (r14 : u.regs 14 = out') (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, c7, c6⟩ := programFree (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room top frame some
    (h.cells (176#64, 8, new) (by simp [finalCells, programCells]))
    (h.cells (192#64, 8, new + word l) (by simp [finalCells, programCells]))
  refine .code path ?_
  have h2 := h.link fixed finalAbove call
  refine h2.destroy fixed finalAbove call (path.direction.trans df) (by decide) c7 c6 small
    fun v back keep h3 => ?_
  obtain ⟨pcV, r4V, keptV, tlsV, dfV⟩ := back
  rw [calleeSaved_all] at keptV
  obtain ⟨v3, v5, v12, v13, v14, v15⟩ := keptV
  have statusV : readLE v.mem R.err 4 = code := by
    refine (h2.state.status fixed keep (by decide) (List.forall_mem_singleton.mpr
      (by simp [verifyBlocks]))).trans ?_
    exact (h.linkStatus fixed call).trans status
  obtain ⟨pcW, g2, f2, m2, fs2⟩ := v
  dsimp only at *
  subst pcV tlsV
  obtain ⟨-, w, path2, pcW, tlsW, ⟨w4, w5, -⟩, w14, w12, w13, w3, same⟩ := commonLast (f := f2)
    (r := g2) (fs := fs2) (fixed.linked.work fixed.ses h3.work) room (v5.trans frame)
    (h3.cells _ List.mem_cons_self) (v14.trans r14)
  have h4 := h3.put fixed 80#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide)
    (w := out' + word (24 * cap') - out') (by
      rw [final_slots, program_slots]
      decide)
  dsimp only at same
  rw [blockSize] at h4 same
  have h5 := h4.forget (news := R.exits ++ [(56#64, 8, out' + word (24 * rows'.length)),
    (80#64, 8, word (24 * cap'))]) (by simp [finalCells, programCells]; tauto)
  rw [← same] at h5
  exact .code path2 (verifyExit fixed h5 ⟨pcW, tlsW, path2.direction.trans dfV, w4.trans r4V,
    w5.trans (v5.trans frame), w12.trans (v12.trans r12), w13.trans (v13.trans r13),
    w3.trans (v3.trans r3)⟩ w14 (by
      rw [same, fixed.statusPut _ _ (by decide)]
      exact statusV) next)

/-- The slots that the exits set are apart from the variables. -/
private theorem programApart : ∀ o ∈ [((40#64 : Word), 8), (56#64, 8)],
    ∀ z ∈ cellSlots (programCells R new l), SlotsApart o z := by
  rw [program_slots]
  decide

/-- The variables lie in the frame. -/
private theorem programFit :
    ∀ o ∈ cellSlots (programCells R new l), (o.1 + 68560#64).toNat + o.2 ≤ 69328 := by
  rw [program_slots]
  decide

/-- The two stores of the exits. -/
private theorem programStage
    (h : VerifyStage H S base start R mine k m (programCells R new l) out cap rows out' cap' rows'
      [(new, l)])
    (fixed : VerifyFixed p H lib S base start fs R) :
    VerifyStage H S base start R mine k
      (storeLE 8 (storeLE 8 m (R.sp + 56#64) (out' + word (24 * rows'.length))) (R.sp + 40#64)
        (out' + word (24 * cap'))) (finalCells R new l out' rows'.length cap') out cap rows out'
      cap' rows' [(new, l)] :=
  (h.put fixed 56#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide)
    (programApart _ (by decide))).put fixed 40#64 8 (fun m a => StackReads.eight ..) (by decide)
      (by decide) (by
        intro z mem
        rcases List.mem_cons.mp mem with rfl | mem
        · dsimp only
          decide
        · exact programApart _ (by decide) z mem)

/-- A small status is stored as it is. -/
private theorem status_stored {w : Word} (low : (w.truncate 32).zeroExtend 64 = w) (a : Word) :
    readLE (storeLE 4 m a w) a 4 = w := (StackReads.four ..).trans low

/-- The success exit. -/
theorem leaveProgramAccept (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : RunSite fs R (verifyEntry + 1035) u) (r0 : u.regs 0 = out)
    (r2 : u.regs 2 = out + word (24 * rows.length))
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have h0 := h.mark fixed 0#64 programFit
  have h1 := programStage h0 fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, -⟩, t14, t12, t13, t3, same⟩ := acceptExit (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame r15 fixed.errSome
    fixed.errOwn h0.copyBounds
  exact .code path (leaveProgram fixed (same.symm ▸ h1) some small ⟨pcT, tlsT,
    path.direction.trans df, k4.trans top, k5.trans frame, t12, t13.trans r0, t3.trans r2⟩ t14 (by
      rw [same, fixed.statusPut _ _ (by decide), fixed.statusPut _ _ (by decide)]
      exact status_stored (by decide) _) fun v done =>
        next v { done with value := done.value.trans r12 })

/-- The way from a failure to the common exit. -/
private theorem programFailure (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (finalCells R new l out' rows'.length cap') out
      cap rows out' cap' rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite fs R (verifyEntry + 1629) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length)) (r14 : u.regs 14 = out')
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, t12, regs, same⟩ := failedVerdict (f := f) (r := r) (fs := fsU)
    (fixed.linked.work fixed.ses h.work)
  exact .code path (leaveProgram fixed (same.symm ▸ h) some small ⟨pcT, tlsT,
    path.direction.trans df, (regs 4 (by decide)).trans r4, (regs 5 (by decide)).trans r5, t12,
    (regs 13 (by decide)).trans r13, (regs 3 (by decide)).trans r3⟩
    ((regs 14 (by decide)).trans r14) (same ▸ status) next)

/-- The exit after a witness program that has failed. The status is set. -/
theorem leaveProgramFailed (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite fs R (verifyEntry + 1751) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length)) (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have h1 := programStage h fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, k15⟩, t14, t13, t3, same⟩ := failedProgram (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) r5
    h.copyBounds
  exact .code path (programFailure fixed (same.symm ▸ h1) some small ⟨pcT, tlsT,
    path.direction.trans df, k4.trans r4, k5.trans r5, k15.trans r15⟩ (t13.trans r13)
    (t3.trans r3) t14 (by
      rw [same, fixed.statusPut _ _ (by decide), fixed.statusPut _ _ (by decide)]
      exact status) next)

/-- The exit after an unlocking script that is not empty. -/
theorem leaveMalleated (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (programCells R new l) out cap rows out' cap'
      rows' [(new, l)]) (some : new ≠ 0) (small : l < 2 ^ 64)
    (site : VerifySite fs R (verifyEntry + 1864) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length))
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 40 v → Served p lib post v) :
    Served p lib post u := by
  have h1 := (programStage h fixed).mark fixed 40#64 finalFit
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, k15⟩, t14, t13, t3, same⟩ := malleatedExit (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) r5
    r15 fixed.errSome fixed.errOwn h.copyBounds
  exact .code path (programFailure fixed (same.symm ▸ h1) some small ⟨pcT, tlsT,
    path.direction.trans df, k4.trans r4, k5.trans r5, k15.trans r15⟩ (t13.trans r13)
    (t3.trans r3) t14 (by
      rw [same]
      exact status_stored (by decide) _) next)

end BtcLean.Impl.ISA.X86.ScriptHash
