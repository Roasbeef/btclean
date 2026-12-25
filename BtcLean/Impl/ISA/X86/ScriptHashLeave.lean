import BtcLean.Impl.ISA.X86.ScriptHashExit
import BtcLean.Impl.ISA.X86.ScriptHashPut

/-!
  # From the exits of VerifyScript to its caller on x86-64

  Checked claims:
  * Each exit releases both stacks and returns its verdict and its status.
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
  {base start m : Memory} {fs code value out out' : Word} {R : VerifyCall}
  {mine : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- The saved registers and the guard are apart from the working slots. -/
private theorem exitsApart : ∀ o ∈ [((40#64 : Word), 8), (56#64, 8), (80#64, 8)],
    ∀ z ∈ cellSlots R.exits, SlotsApart o z := by
  intro o mem z mem'
  simp only [VerifyCall.exits, cellSlots, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at mem mem'
  rcases mem with rfl | rfl | rfl <;>
    rcases mem' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- They lie in the frame. -/
private theorem exitsFit : ∀ o ∈ cellSlots R.exits, (o.1 + 68560#64).toNat + o.2 ≤ 69328 := by
  intro z mem
  simp only [VerifyCall.exits, cellSlots, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The variables after the first of the two last stores. -/
private abbrev copyEnd (R : VerifyCall) (out' : Word) (n' : Nat) : List (Word × Nat × Word) :=
  (56#64, 8, out' + word (24 * n')) :: R.exits

/-- They lie in the frame. -/
private theorem copyEndFit {n' : Nat} :
    ∀ o ∈ cellSlots (copyEnd R out' n'), (o.1 + 68560#64).toNat + o.2 ≤ 69328 := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | mem
  · dsimp only
    decide
  · exact exitsFit z mem

/-- The first of the two last stores. -/
private theorem closeFirst
    (h : VerifyStage H S base start R mine k m R.exits out cap rows out' cap' rows' [])
    (fixed : VerifyFixed p H lib S base start fs R) :
    VerifyStage H S base start R mine k
      (storeLE 8 m (R.sp + 56#64) (out' + word (24 * rows'.length)))
      (copyEnd R out' rows'.length) out cap rows out' cap' rows' [] :=
  h.put fixed 56#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide)
    (exitsApart _ (by decide))

/-- The second one completes the state at the release. -/
private theorem closeSecond
    (h : VerifyStage H S base start R mine k m (copyEnd R out' rows'.length) out cap rows out'
      cap' rows' [])
    (fixed : VerifyFixed p H lib S base start fs R) :
    VerifyStage H S base start R mine k
      (storeLE 8 m (R.sp + 80#64) (out' + word (24 * cap') - out'))
      (R.exits ++ [(56#64, 8, out' + word (24 * rows'.length)), (80#64, 8, word (24 * cap'))])
      out cap rows out' cap' rows' [] := by
  have h2 := h.put fixed 80#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide)
    (w := out' + word (24 * cap') - out') (by
      intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · dsimp only
        decide
      · exact exitsApart _ (by decide) z mem)
  rw [blockSize] at h2 ⊢
  exact h2.forget (by simp; tauto)

/-- A small status is stored as it is. -/
private theorem status_stored {w : Word} (low : (w.truncate 32).zeroExtend 64 = w) (a : Word) :
    readLE (storeLE 4 m a w) a 4 = w := (StackReads.four ..).trans low

/-- The exit after a false top element. -/
theorem leaveFalse (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem R.exits out cap rows out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 592) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length))
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 2 v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have h1 := closeSecond ((closeFirst h fixed).mark fixed 2#64 copyEndFit) fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, -⟩, t12, t14, t13, t3, same⟩ := falseExit (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame r15 fixed.errSome
    fixed.errOwn h.copyBounds
  exact .code path (verifyExit fixed (same.symm ▸ h1) ⟨pcT, tlsT, path.direction.trans df,
    k4.trans top, k5.trans frame, t12, t13.trans r13, t3.trans r3⟩ t14 (by
      rw [same, fixed.statusPut _ _ (by decide)]
      exact status_stored (by decide) _) next)

/-- The exit after a failure of the second script. The status is set. -/
theorem leaveFailed (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem R.exits out cap rows out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 1216) u) (r13 : u.regs 13 = out)
    (r3 : u.regs 3 = out + word (24 * rows.length)) (r12 : (u.regs 12).truncate 8 = 0#8)
    (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 code v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have h1 := closeSecond (closeFirst h fixed) fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, -⟩, t14, t12, t13, t3, same⟩ := lockFailed (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame h.copyBounds
  exact .code path (verifyExit fixed (same.symm ▸ h1) ⟨pcT, tlsT, path.direction.trans df,
    k4.trans top, k5.trans frame, t12, t13.trans r13, t3.trans r3⟩ t14 (by
      rw [same, fixed.statusPut _ _ (by decide), fixed.statusPut _ _ (by decide)]
      exact status) fun v done => next v { done with value := done.value.trans r12 })

/-- The variables at the common exit. -/
def leaveCells (R : VerifyCall) (out' : Word) (n' cap' : Nat) : List (Word × Nat × Word) :=
  (40#64, 8, out' + word (24 * cap')) :: (56#64, 8, out' + word (24 * n')) :: (176#64, 8, 0) ::
    R.exits

/-- The common exit. -/
theorem leaveCommon (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (leaveCells R out' rows'.length cap') out cap
      rows out' cap' rows' [])
    (site : CloseSite fs R value out (out + word (24 * rows.length)) (verifyEntry + 1088) u)
    (r14 : u.regs 14 = out') (status : readLE u.mem R.err 4 = code)
    (next : ∀ v, VerifyDone p H S base start fs R mine k value code v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have h0 := h.forget (news := copyEnd R out' rows'.length) (by simp [leaveCells]; tauto)
  have h1 := closeSecond h0 fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r12, r13, r3⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, -⟩, t14, t12, t13, t3, same⟩ := commonExit (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame
    (h.cells (176#64, 8, 0) (by simp [leaveCells])) (h.cells _ List.mem_cons_self) r14
  exact .code path (verifyExit fixed (same.symm ▸ h1) ⟨pcT, tlsT, path.direction.trans df,
    k4.trans top, k5.trans frame, t12.trans r12, t13.trans r13, t3.trans r3⟩ t14 (by
      rw [same, fixed.statusPut _ _ (by decide)]
      exact status) next)

/-- The variables before the common exit. -/
def lateCells (R : VerifyCall) : List (Word × Nat × Word) := (176#64, 8, 0) :: R.exits

/-- They are apart from the two slots that the exits set. -/
private theorem lateApart : ∀ o ∈ [((40#64 : Word), 8), (56#64, 8)],
    ∀ z ∈ cellSlots (lateCells R), SlotsApart o z := by
  intro o mem z mem'
  rcases List.mem_cons.mp mem' with rfl | mem'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;> decide
  · exact exitsApart o (by simp at mem ⊢; tauto) z mem'

/-- The last two stores of the exits. -/
theorem lateStage
    (h : VerifyStage H S base start R mine k m (lateCells R) out cap rows out' cap' rows' [])
    (fixed : VerifyFixed p H lib S base start fs R) :
    VerifyStage H S base start R mine k
      (storeLE 8 (storeLE 8 m (R.sp + 56#64) (out' + word (24 * rows'.length))) (R.sp + 40#64)
        (out' + word (24 * cap'))) (leaveCells R out' rows'.length cap') out cap rows out' cap'
      rows' [] :=
  (h.put fixed 56#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide)
    (lateApart _ (by decide))).put fixed 40#64 8 (fun m a => StackReads.eight ..) (by decide)
      (by decide) (by
        intro z mem
        rcases List.mem_cons.mp mem with rfl | mem
        · dsimp only
          decide
        · exact lateApart _ (by decide) z mem)

/-- They lie in the frame. -/
private theorem lateFit :
    ∀ o ∈ cellSlots (lateCells R), (o.1 + 68560#64).toNat + o.2 ≤ 69328 := by
  intro z mem
  rcases List.mem_cons.mp mem with rfl | mem
  · dsimp only
    decide
  · exact exitsFit z mem

/-- The success exit. -/
theorem leaveAccept (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (lateCells R) out cap rows out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 1035) u) (r0 : u.regs 0 = out)
    (r2 : u.regs 2 = out + word (24 * rows.length)) (r12 : (u.regs 12).truncate 8 = 1#8)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have h0 := h.mark fixed 0#64 lateFit
  have h1 := lateStage h0 fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, -⟩, t14, t12, t13, t3, same⟩ := acceptExit (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame r15 fixed.errSome
    fixed.errOwn h0.copyBounds
  exact .code path (leaveCommon fixed (same.symm ▸ h1) ⟨pcT, tlsT, path.direction.trans df,
    k4.trans top, k5.trans frame, t12, t13.trans r0, t3.trans r2⟩ t14 (by
      rw [same, fixed.statusPut _ _ (by decide), fixed.statusPut _ _ (by decide)]
      exact status_stored (by decide) _) fun v done =>
        next v { done with value := done.value.trans r12 })

/-- The success exit with the bounds of the stack still to be loaded. -/
theorem leaveLoad (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (lateCells R) out cap rows out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 1021) u) (r12 : (u.regs 12).truncate 8 = 1#8)
    (next : ∀ v, VerifyDone p H S base start fs R mine k 1 0 v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨b0, b1, -⟩ := h.stackBounds
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, k15⟩, t0, t2, t12, same⟩ := acceptLoad (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame b0 b1
  exact .code path (leaveAccept fixed (same.symm ▸ h) ⟨pcT, tlsT, path.direction.trans df,
    k4.trans top, k5.trans frame, k15.trans r15⟩ t0 t2 (lowByte_eq t12 r12) next)

/-- The exit after an unexpected witness. -/
theorem leaveWitness (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (lateCells R) out cap rows out' cap' rows' [])
    (site : VerifySite fs R (verifyEntry + 1576) u) (r0 : u.regs 0 = out)
    (r2 : u.regs 2 = out + word (24 * rows.length))
    (next : ∀ v, VerifyDone p H S base start fs R mine k 0 42 v → Served p lib post v) :
    Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have h0 := h.mark fixed 42#64 lateFit
  have h1 := lateStage h0 fixed
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, top, frame, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, t, path, pcT, tlsT, ⟨k4, k5, -⟩, t14, t12, t13, t3, same⟩ := witnessExit (f := f)
    (fs := fsU) linked (fixed.frame.room fixed.ses (by decide)) frame r15 fixed.errSome
    fixed.errOwn h0.copyBounds
  exact .code path (leaveCommon fixed (same.symm ▸ h1) ⟨pcT, tlsT, path.direction.trans df,
    k4.trans top, k5.trans frame, t12, t13.trans r0, t3.trans r2⟩ t14 (by
      rw [same, fixed.statusPut _ _ (by decide), fixed.statusPut _ _ (by decide)]
      exact status_stored (by decide) _) next)

/-- A witness that no program has used must be empty. -/
theorem leaveTested (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows' [])
    (had : (8#64, 1, 0) ∈ vals) (cell : (80#64, 8, R.witness) ∈ vals)
    (late : ∀ v ∈ lateCells R, v ∈ vals) (site : VerifySite fs R (verifyEntry + 1543) u)
    (r0 : u.regs 0 = out) (r2 : u.regs 2 = out + word (24 * rows.length))
    (r12 : (u.regs 12).truncate 8 = 1#8)
    (accept : R.items = [] → ∀ v, VerifyDone p H S base start fs R mine k 1 0 v →
      Served p lib post v)
    (reject : R.items ≠ [] → ∀ v, VerifyDone p H S base start fs R mine k 0 42 v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, df, r4, r5, r15⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨names, trail, -⟩ := h.trail
  have gap : Clear R.ranges R.witness 16 :=
    Clear.apart (r := (R.witness, 16)) fixed.witnessClear
  have w0 := trail.keeps.read (fixed.witnessOwned.head 8 (by decide))
    (by simpa using gap.field 0 8 (by decide))
  have w1 := trail.keeps.read (fixed.witnessOwned.field 8 8 (by decide))
    (gap.field 8 8 (by decide))
  obtain ⟨-, w, path, pcW, tlsW, ⟨w4, w5, w15⟩, x0, x2, w12, same⟩ := witnessTest (f := f)
    (fs := fsU) (fixed.linked.work fixed.ses h.work) (fixed.frame.room fixed.ses (by decide)) r5
    (h.cells _ had) (h.cells _ cell) fixed.witnessRead w0 w1
  have stage := h.forget late
  refine .code path ?_
  have site (pc : Word) (at_ : w.pc = pc) : VerifySite fsU R pc w := ⟨at_, tlsW,
    path.direction.trans df, w4.trans r4, w5.trans r5, w15.trans r15⟩
  by_cases empty : R.items = []
  · exact leaveAccept fixed (same.symm ▸ stage)
      (site _ (pcW.trans (ite_eq_left (fixed.witnessEmpty.mpr empty)))) (x0.trans r0)
      (x2.trans r2) (lowByte_eq w12 r12) (accept empty)
  · exact leaveWitness fixed (same.symm ▸ stage)
      (site _ (pcW.trans (ite_eq_right (mt fixed.witnessEmpty.mp empty)))) (x0.trans r0)
      (x2.trans r2) (reject empty)

end BtcLean.Impl.ISA.X86.ScriptHash
