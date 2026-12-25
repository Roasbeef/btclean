import BtcLean.Impl.ISA.X86.ScriptHashLeave
import BtcLean.Impl.ISA.X86.ScriptHashVerdictCode

/-!
  # The end of VerifyScript after a failed redeem script on x86-64

  Checked claims:
  * After a failure the block of the redeem script and both stacks are
    released, and the caller gets the verdict false with the status.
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
  {base start m heap : Memory} {fs code out out' dst : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k l cap cap' : Nat} {rows rows' : List StackRow} {u : State}
  {post : State → Prop}

/-- The state after the redeem script has run. -/
abbrev HeldStage (H : Heap (Data p)) (S : Word × Nat) (base start : Memory) (R : VerifyCall)
    (mine : List (Word × Nat)) (k : Nat) (m : Memory) (dst : Word) (l : Nat) (out : Word)
    (cap : Nat) (rows : List StackRow) (out' : Word) (cap' : Nat) (rows' : List StackRow)
    (temp : List (Word × Nat)) : Prop :=
  VerifyStage H S base start R mine k m (heldCells R dst l out' rows'.length cap') out cap rows
    out' cap' rows' temp

/-- A long script has a pointer variable. -/
theorem heldPointer (long : ¬l ≤ 28) {n : Nat} :
    ((240#64 : Word), 8, dst) ∈ heldCells R dst l out n cap := by
  simp [heldCells, placeCells, long]

/-- The exits need some of the variables. -/
theorem heldLeave {n : Nat} :
    ∀ v ∈ leaveCells R out n cap, v ∈ heldCells R dst l out n cap := by
  intro v mem
  refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))
  exact leaveCells_sub v mem

/-- A call keeps the status word. -/
theorem VerifyStage.linkStatus {vals : List (Word × Nat × Word)} {temp : List (Word × Nat)}
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) {pc back : Word} {g : Nat → Word}
    (call : Calling R.sp fs g m pc back u) : readLE u.mem R.err 4 = readLE m R.err 4 := by
  have keep := linkChanges call
  refine h.state.status (rs := []) (os := [(18446744073709551608#64, 8)]) fixed
    (.changes keep fun r mem => h.work.owned ⟨S, List.mem_cons_self, ?_⟩) (by decide) (by simp)
  exact (R.slots (os := [(18446744073709551608#64, 8)]) (by decide) r mem).trans
    fixed.frame.inside

/-- The verdict false after the release of the script. -/
private theorem failedLast (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows' [])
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
  exact .code path (leaveCommon fixed (same.symm ▸ h.forget heldLeave) ⟨pcT, tlsT,
    path.direction.trans df, (regs 4 (by decide)).trans r4, (regs 5 (by decide)).trans r5, t12,
    (regs 13 (by decide)).trans r13, (regs 3 (by decide)).trans r3⟩
    ((regs 14 (by decide)).trans r14) (same ▸ status) (by decide) next)

/-- The verdict is false and the status is set. -/
theorem afterFailure (fixed : VerifyFixed p H lib S base start fs R)
    (h : HeldStage H S base start R mine k u.mem dst l out cap rows out' cap' rows'
      (heldBlocks dst l)) (small : l ≤ 520)
    (site : VerifySite fs R (verifyEntry + 2855) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length)) (r14 : u.regs 14 = out')
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, regs, same⟩ := failedSize (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room r5 small (h.cells _ List.mem_cons_self)
  have dfT := path.direction.trans df
  refine .code path ?_
  by_cases le : l ≤ 28
  · have none : heldBlocks dst l = [] := ite_eq_left le
    rw [none] at h
    rw [ite_eq_left le] at pcT
    exact failedLast fixed (same.symm ▸ h) ⟨pcT, tlsT, dfT, (regs 4).trans r4, (regs 5).trans r5,
      (regs 15).trans r15⟩ ((regs 13).trans r13) ((regs 3).trans r3) ((regs 14).trans r14)
      (same ▸ status) next
  · have one : heldBlocks dst l = [(dst, l)] := ite_eq_right le
    rw [one] at h
    rw [ite_eq_right le] at pcT
    obtain ⟨pcU, g, f', m', fs'⟩ := t
    dsimp only at *
    subst pcT tlsT same
    have linked := fixed.linked.work fixed.ses h.work
    obtain ⟨-, c, path2, call, c7⟩ := failedFree (f := f') (fs := fs') linked room
      ((regs 4).trans r4) ((regs 5).trans r5) (h.cells _ (heldPointer le))
    refine .code path2 ?_
    have h2 := h.link fixed heldAbove call
    refine h2.giveBack fixed heldAbove call (path2.direction.trans dfT) (by decide) c7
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
    obtain ⟨-, w, path3, pcW, tlsW, regs3, same3⟩ := failedJoin (f := f2) (r := g2) (fs := fs2)
      (fixed.linked.work fixed.ses h3.work)
    exact .code path3 (failedLast fixed (same3.symm ▸ h3) ⟨pcW, tlsW, path3.direction.trans dfV,
      (regs3 4).trans r4V, (regs3 5).trans (v5.trans ((regs 5).trans r5)),
      (regs3 15).trans (v15.trans ((regs 15).trans r15))⟩
      ((regs3 13).trans (v13.trans ((regs 13).trans r13)))
      ((regs3 3).trans (v3.trans ((regs 3).trans r3)))
      ((regs3 14).trans (v14.trans ((regs 14).trans r14))) (same3 ▸ statusV) next)

end BtcLean.Impl.ISA.X86.ScriptHash
