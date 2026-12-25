import BtcLean.Impl.ISA.X86.CorePushOnly
import BtcLean.Impl.ISA.X86.ScriptHashHash
import BtcLean.Impl.ISA.X86.ScriptHashLeave
import BtcLean.Impl.ISA.X86.ScriptHashPushCode

/-!
  # The push-only rule of VerifyScript on x86-64

  Before the redeem script runs, the unlocking script must only push data.
  Then the copy of the stack becomes the stack again.

  Checked claims:
  * An unlocking script with other operations fails with the reference code.
  * Otherwise the two stacks are exchanged with all their elements.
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
  {base start m heap : Memory} {fs out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {j k n cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- New headers exchange the two stacks. -/
theorem VerifyStage.exchange
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R)
    (keep : Changes (spots R.sp vectorSlots) m heap)
    (gap : ∀ o ∈ vectorSlots, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (main : Bounds heap R.sp 112#64 out' (out' + word (24 * rows'.length))
      (out' + word (24 * cap')))
    (copy : Bounds heap R.sp 144#64 out (out + word (24 * rows.length)) (out + word (24 * cap))) :
    VerifyStage H S base start R mine k heap vals out' cap' rows' out cap rows temp := by
  have inside (r : Word × Nat) (mem : r ∈ spots R.sp vectorSlots) : Part r S :=
    (R.slots (by decide) r mem).trans fixed.frame.inside
  have state := (h.state.changes (rs := []) (os := vectorSlots) fixed keep (by simp) (by decide)
    (h.cells.changes keep (spots_apart gap))).perm (more := verifyBlocks out' cap' rows' out cap
      rows temp) (List.perm_append_comm_assoc ..)
  have owned (b : Word × Nat) (mem : b ∈ verifyBlocks out cap rows out' cap' rows' temp) :
      H.Owned m b.1 b.2 := h.state.owned mem
  have keeps : H.Keeps (spots R.sp vectorSlots) m heap :=
    .changes keep fun r mem => h.work.owned ⟨S, List.mem_cons_self, inside r mem⟩
  have first (b : Word × Nat) (mem : b ∈ stackBlocks out cap rows) :
      b ∈ verifyBlocks out cap rows out' cap' rows' temp := List.mem_append_left _ mem
  have second (b : Word × Nat) (mem : b ∈ stackBlocks out' cap' rows') :
      b ∈ verifyBlocks out cap rows out' cap' rows' temp :=
    List.mem_append_right _ (List.mem_append_left _ mem)
  obtain ⟨m0, m1, m2⟩ := main
  obtain ⟨c0, c1, c2⟩ := copy
  refine ⟨state.cells, ⟨m0, ?_, ?_, h.copy.fits, h.copy.small, h.copy.null, ?_⟩,
    ⟨c0, ?_, ?_, h.stack.fits, h.stack.small, h.stack.null, ?_⟩, h.copyShort, h.short,
    state.work, state.trail⟩
  · simpa only [BitVec.add_assoc] using m1
  · simpa only [BitVec.add_assoc] using m2
  · exact h.copy.kept keeps (fun b mem => owned b (second b mem))
      (fun r mem => h.copy.apartFront fun b mem' => h.away (inside r mem) b (second b mem'))
      fun r mem b mem' => h.away (inside r mem) b (second b (List.mem_append_right _ mem'))
  · simpa only [BitVec.add_assoc] using c1
  · simpa only [BitVec.add_assoc] using c2
  · exact h.stack.kept keeps (fun b mem => owned b (first b mem))
      (fun r mem => h.stack.apartFront fun b mem' => h.away (inside r mem) b (first b mem'))
      fun r mem b mem' => h.away (inside r mem) b (first b (List.mem_append_right _ mem'))

/-- The variables that the redeem script part keeps. -/
def ruleCells (R : VerifyCall) : List (Word × Nat × Word) :=
  (8#64, 1, 0) :: (32#64, 4, witnessFlag R.flags) :: (176#64, 8, 0) :: R.cells

/-- The variables after the exchange. The copy is now at `out`. -/
def swapCells (R : VerifyCall) (out : Word) (n cap : Nat) : List (Word × Nat × Word) :=
  (56#64, 8, out + word (24 * n)) :: (40#64, 8, out + word (24 * cap)) :: ruleCells R

/-- The slots of these variables. -/
theorem swap_slots : cellSlots (swapCells R out n cap) = [((56#64 : Word), 8), (40#64, 8),
    (8#64, 1), (32#64, 4), (176#64, 8), (696#64, 8), (712#64, 8), (720#64, 8), (728#64, 8),
    (736#64, 8), (744#64, 8), (752#64, 8), (760#64, 8), (48#64, 8), (64#64, 8), (72#64, 8),
    (80#64, 8), (88#64, 4)] := rfl

/-- The two bounds of the copy are stored. -/
private theorem boundsStage
    (h : VerifyStage H S base start R mine k m (ruleCells R) out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start fs R) {a : Word} :
    VerifyStage H S base start R mine k (storeLE 8 (storeLE 8 m (R.sp + 40#64)
      (a + word (24 * n))) (R.sp + 56#64) (a + word (24 * j))) (swapCells R a j n) out cap rows
      out' cap' rows' temp := by
  have slots : cellSlots (ruleCells R) = (cellSlots (swapCells R a j n)).drop 2 := rfl
  refine (h.put fixed 40#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide) ?_).put
    fixed 56#64 8 (fun m a => StackReads.eight ..) (by decide) (by decide) ?_
  · rw [slots, swap_slots]
    decide
  · rw [cellSlots, List.map_cons, ← cellSlots, slots, swap_slots]
    dsimp only
    decide

/-- The common exit needs some of them. -/
theorem leaveCells_sub : ∀ v ∈ leaveCells R out n cap, v ∈ swapCells R out n cap := by
  simp only [leaveCells, swapCells, ruleCells, VerifyCall.cells, List.forall_mem_cons]
  exact ⟨by simp, by simp, by simp, fun v mem => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ mem)))))⟩

/-- The slot of the program pointer is not in use. -/
private theorem pointerFree : ∀ z ∈ cellSlots (testCells R), SlotsApart (16#64, 8) z := by
  have slots : cellSlots (testCells R) = (8#64, 1) :: (32#64, 4) :: (176#64, 8) :: (56#64, 8) ::
    cellSlots R.cells := rfl
  rw [slots, cells_slots]
  decide

/-- The call of IsPushOnly and the test of its result. -/
private theorem pushTest (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' temp)
    (site : RunSite fs R (verifyEntry + 2104) u)
    (next : ∀ v, RunSite fs R (if Script.isPushOnly R.sigCode = true then verifyEntry + 2239 else
        verifyEntry + 2192) v →
      v.regs 14 = out → v.regs 0 = out' → v.regs 6 = out' + word (24 * rows'.length) →
      v.regs 2 = out' + word (24 * cap') →
      VerifyStage H S base start R mine k v.mem (swapCells R out rows.length cap) out cap rows
        out' cap' rows' temp → Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨⟨pcE, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, c, path, call, r7⟩ := pushCall (f := f) (fs := fsU)
    (fixed.linked.work fixed.ses h.work) room top frame
    (h.cells (72#64, 8, R.sig) (by simp [testCells, VerifyCall.cells]))
  have h2 := h.put fixed 16#64 8 (fun m a => StackReads.eight ..) (w := R.sp + 176#64)
    (by decide) (by decide) pointerFree
  have h3 := h2.link fixed (pointerAbove testAbove) call
  have ranges : R.range ∈ R.ranges := by simp [VerifyCall.ranges]
  obtain ⟨names, trail, -⟩ := h3.trail
  have callee : R.sp = R.sp - 64#64 + 64#64 := (BitVec.sub_add_cancel ..).symm
  have low : R.sp - 64#64 - BitVec.ofNat 64 4032 = R.sp + 18446744073709547520#64 := by
    rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (R.sp + ·) (by decide)
  have inner := fixed.frame.callee (low := 4032) (taken := 64) callee (by decide) (by decide)
    (by decide)
  have slot := R.slot 18446744073709547520#64 4096 (by decide)
  have called := call
  rw [callee] at called
  obtain ⟨w, path1, site, keep, value⟩ := pushOnly called (path.direction.trans df)
    ⟨inner.room fixed.ses (by decide), by decide, fixed.ses.tls, fixed.ses.away.mono inner.inside,
      (fixed.sig.objectClear _ ranges).mono (low ▸ slot),
      (fixed.sig.clear _ ranges).mono (low ▸ slot)⟩ r7
    ⟨fixed.linked.work fixed.ses h3.work, fixed.ses.code h3.work, fixed.ses.canary h3.work,
      fixed.sig.now trail⟩
  rw [← callee] at site
  have value : (w.regs 0).truncate 8 = if Script.isPushOnly R.sigCode = true then
      (1 : BitVec 8) else 0 := by
    rw [value]
    split <;> rfl
  refine .code (path.trans path1) ?_
  replace keep : Changes (spots R.sp scratchSlots) c.mem w.mem := keep.parts fun q mem => by
    obtain rfl : q = (R.sp - 64#64 + 18446744073709551520#64, 152) := List.mem_singleton.mp mem
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact Part.offsets (by decide)
  have h4 := (h3.changes (os := scratchSlots) fixed keep (by decide) (by decide)
    (h3.cells.changes keep (spots_apart (List.forall_mem_singleton.mpr fun z mem =>
      (pointerAbove testAbove z mem).1)))).forget (news := ruleCells R)
        (by simp [testCells, ruleCells]; tauto)
  obtain ⟨pcW, topW, keptW, tlsW, dfW⟩ := site
  rw [calleeSaved_all] at keptW
  obtain ⟨w3, w5, w12, w13, w14, w15⟩ := keptW
  obtain ⟨pcX, rW, fW, mW, fsW⟩ := w
  dsimp only at *
  subst pcW tlsW
  obtain ⟨-, x, path2, pcX, tlsX, ⟨x4, x5, x15⟩, x12, x14, x0, x6, x2, same⟩ := pushReturn
    (f := fW) (fs := fsW) (fixed.linked.work fixed.ses h4.work) room (w5.trans frame) value
    h4.stackBounds h4.copyBounds
  have h5 := boundsStage (a := out) (n := cap) (j := rows.length) h4 fixed
  rw [← same] at h5
  exact .code path2 (next x ⟨⟨pcX, tlsX, path2.direction.trans dfW, x4.trans topW,
    x5.trans (w5.trans frame), x15.trans (w15.trans r15)⟩, x12.trans (w12.trans r12)⟩ x14 x0 x6 x2
    h5)

/-- The push-only test up to the first EvalScript call for a redeem script. -/
theorem afterPush (fixed : VerifyFixed p H lib S base start fs R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' [])
    (site : RunSite fs R (verifyEntry + 2104) u) (some : rows' ≠ [])
    (reject : Script.isPushOnly R.sigCode = false → ∀ v,
      VerifyDone p H S base start fs R mine k 0 25 v → Served p lib post v)
    (next : Script.isPushOnly R.sigCode = true → ∀ v, RunSite fs R (verifyEntry + 2304) v →
      v.regs 14 = out → v.regs 6 = out' + word (24 * rows'.length) →
      VerifyStage H S base start R mine k v.mem (swapCells R out rows.length cap) out' cap' rows'
        out cap rows [] → Served p lib post v) : Served p lib post u := by
  refine pushTest fixed h site fun x site x14 x0 x6 x2 h5 => ?_
  have room := fixed.frame.room fixed.ses (by decide)
  have linked := fixed.linked.work fixed.ses h5.work
  obtain ⟨pcY, rX, fX, mX, fsX⟩ := x
  obtain ⟨⟨pcX, tls, df, top, frame, r15⟩, r12⟩ := site
  dsimp only at *
  subst tls
  by_cases ok : Script.isPushOnly R.sigCode = true
  · rw [ite_eq_left ok] at pcX
    subst pcX
    obtain ⟨-, y, path3, pcY, tlsY, ⟨y4, y5, y15⟩, y14, y12, y6, keep, main, copy⟩ := swapStacks
      (f := fX) (fs := fsX) linked room frame x14 x0 x6 x2
      (h5.cells _ List.mem_cons_self) (h5.cells _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun eq => by
        have := h5.copy.fits
        have := h5.copy.small
        have pos := List.length_pos_of_ne_nil some
        have := Counts.differ out' (show 0 < 24 * rows'.length by omega) (by omega)
        simp [eq] at this)
    refine .code path3 (next ok y ⟨⟨pcY, tlsY, path3.direction.trans df,
      y4.trans top, y5.trans frame,
      y15.trans r15⟩, y12.trans r12⟩ y14 y6
      (h5.exchange fixed keep ?_ main copy))
    rw [swap_slots]
    decide
  · rw [ite_eq_right ok] at pcX
    subst pcX
    have h6 := h5.mark fixed 25#64 (by rw [swap_slots]; decide)
    obtain ⟨-, y, path3, pcY, tlsY, ⟨y4, y5, y15⟩, y14, y12, y13, y3, same3⟩ := pushExit
      (f := fX) (fs := fsX) linked room frame r15 fixed.errSome fixed.errOwn x14 x0 x6 x2
      (h6.cells _ List.mem_cons_self)
    have h7 := boundsStage (a := out') (n := cap') (j := rows'.length)
      (h6.forget (news := ruleCells R) (by simp [swapCells]; tauto)) fixed
    refine .code path3 (leaveCommon fixed (same3.symm ▸ h7.forget leaveCells_sub) ⟨pcY, tlsY,
      path3.direction.trans df, y4.trans top, y5.trans frame,
      y12, y13, y3⟩ y14 ?_ (by decide) (reject (by simpa using ok)))
    rw [same3, fixed.statusPut _ _ (by decide), fixed.statusPut _ _ (by decide)]
    exact (StackReads.four ..).trans (by decide)

end BtcLean.Impl.ISA.X86.ScriptHash
