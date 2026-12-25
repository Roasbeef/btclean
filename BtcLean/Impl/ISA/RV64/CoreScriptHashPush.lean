import BtcLean.Impl.ISA.RV64.CorePushOnly
import BtcLean.Impl.ISA.RV64.CoreScriptHashHash
import BtcLean.Impl.ISA.RV64.CoreScriptHashLeave

/-!
  # The push-only rule of VerifyScript on RV64

  Before the redeem script runs, the unlocking script must only push data.
  Then the copy of the stack becomes the stack again.

  Checked claims:
  * An unlocking script with other operations fails with the reference code.
  * Otherwise the two stacks are exchanged with all their elements.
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
  {base start m heap : Memory} {out out' : Word} {R : VerifyCall}
  {mine temp : List (Word × Nat)} {k cap cap' : Nat} {rows rows' : List StackRow}
  {vals : List (Word × Nat × Word)} {u : State} {post : State → Prop}

/-- New headers exchange the two stacks. -/
theorem VerifyStage.exchange
    (h : VerifyStage H S base start R mine k m vals out cap rows out' cap' rows' temp)
    (fixed : VerifyFixed p H lib S base start R)
    (keep : Changes (spots R.sp vectorSlots) m heap)
    (gap : ∀ o ∈ vectorSlots, ∀ z ∈ cellSlots vals, SlotsApart o z)
    (main : Bounds heap R.sp 56#64 out' (out' + word (24 * rows'.length))
      (out' + word (24 * cap')))
    (copy : Bounds heap R.sp 80#64 out (out + word (24 * rows.length)) (out + word (24 * cap))) :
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
    ⟨c0, ?_, ?_, h.stack.fits, h.stack.small, h.stack.null, ?_⟩, h.copyEven, h.even,
    h.copyShort, h.short, state.work, state.trail⟩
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

/-- The call of IsPushOnly. -/
private theorem pushTest (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' temp)
    (site : VerifySite R.ruled (verifyEntry + 1162) u)
    (next : ∀ v, VerifySite R.ruled (verifyEntry + 1172) v →
      v.regs 10 = (if Script.isPushOnly R.sigCode then 1 else 0) →
      VerifyStage H S base start R mine k v.mem (testCells R) out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses
  obtain ⟨pcU, r, m⟩ := u
  obtain rfl : pcU = verifyEntry + 1162 := site.pc
  have hold := site.regs
  dsimp only at *
  obtain ⟨c, path, pcC, link, regsC, arg, same⟩ := pushCall
    (fixed.linked.work fixed.ses h.work) room hold
  have h2 := h.first fixed (w := R.sp + 104#64) testFree
  rw [← same] at h2
  obtain ⟨pcU, rC, mC⟩ := c
  dsimp only at *
  subst pcC
  have at_ : R.sp = R.sp - word 96 + word 96 := (BitVec.sub_add_cancel ..).symm
  obtain ⟨room', seen⟩ := h2.leafReady fixed (low := 4000) at_ (by decide) (by decide)
  obtain ⟨obj, bytes⟩ := fixed.sig.below (low := 4000) at_ (by decide)
  obtain ⟨news, trail, -⟩ := h2.trail
  have own := fixed.sig.now trail
  obtain ⟨w, path2, siteW, keepW, valueW⟩ := pushOnly room' (by decide)
    ((mainRegs (ruledRegs regsC)).1.trans at_) link arg
    ⟨fixed.linked.work fixed.ses h2.work, fixed.ses.code h2.work, seen, own, obj, bytes,
      fixed.ses.ends own.read⟩
  change CallSite (R.sp - word 96 + word 96) _ _ _ at siteW
  rw [← at_] at siteW
  refine .code (path.trans path2) (next w ⟨siteW.pc, backRegs regsC siteW ruledOwn⟩ valueW
    (h2.leaf fixed testAbove keepW fun q mem => ?_))
  obtain rfl : q = (R.sp - word 96 + 18446744073709551504#64, 208) := List.mem_singleton.mp mem
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact Part.offsets (by decide)

/-- The push-only test up to the first step of the redeem script. -/
theorem afterPush (fixed : VerifyFixed p H lib S base start R)
    (h : VerifyStage H S base start R mine k u.mem (testCells R) out cap rows out' cap' rows' [])
    (site : VerifySite R.ruled (verifyEntry + 1162) u) (some : rows' ≠ [])
    (reject : Script.isPushOnly R.sigCode = false → ∀ v,
      VerifyDone p H S base start R mine k 0 25 v → Served p lib post v)
    (next : Script.isPushOnly R.sigCode = true → ∀ v,
      VerifySite (R.swapped out (out + word (24 * rows.length)) (out + word (24 * cap))
        (out' + word (24 * rows'.length))) (verifyEntry + 1250) v →
      VerifyStage H S base start R mine k v.mem (testCells R) out' cap' rows' out cap rows [] →
      Served p lib post v) : Served p lib post u := by
  refine pushTest fixed h site fun v site value h => ?_
  have room := fixed.frame.room fixed.ses
  have linked := fixed.linked.work fixed.ses h.work
  have main := h.stackBounds
  have copy := h.copyBounds
  obtain ⟨pcU, r, m⟩ := v
  obtain rfl : pcU = verifyEntry + 1172 := site.pc
  have hold := site.regs
  dsimp only at *
  by_cases ok : Script.isPushOnly R.sigCode = true
  · rw [ite_eq_left ok] at value
    obtain ⟨t, path, pc, regs, keep, main', copy'⟩ := pushPassed linked room hold value main copy
      (fun eq => by
        have := h.copy.fits
        have := h.copy.small
        have pos := List.length_pos_of_ne_nil some
        have := X86.Counts.differ out' (show 0 < 24 * rows'.length by omega) (by omega)
        simp [eq] at this)
    refine .code path (next ok t ⟨pc, regs⟩ (h.exchange fixed keep ?_ main' copy'))
    rw [test_slots]
    decide
  · rw [ite_eq_right ok] at value
    obtain ⟨t, path, pc, regs, same⟩ := pushFailed linked room hold value fixed.errSome
      fixed.errWrite copy
    refine .code path (leaveCommon fixed (same.symm ▸ h.mark fixed 25#64 testAbove)
      (by simp [testCells]; tauto) (by simp [testCells]) ⟨pc, regs⟩ ?_
      (reject (by simpa using ok)))
    rw [same]
    exact (X86.StackReads.four ..).trans (by decide)

end BtcLean.Impl.ISA.RV64.CoreScriptHash
