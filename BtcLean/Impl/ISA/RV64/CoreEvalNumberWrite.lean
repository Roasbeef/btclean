import BtcLean.Impl.ISA.RV64.CoreEvalNumberEnd

/-!
  # The call of CScriptNum::serialize on RV64

  The handlers of the arithmetic opcodes turn their result into bytes. The
  result is a vector in the frame of EvalScript, whose block is a temporary
  block of the handler.

  Checked claims:
  * The vector holds the minimal encoding of the number.
  * Zero gives an empty vector without a block.
  * The other slots of the frame keep their values.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script.ScriptNum (magnitudeBytes encode)
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m : Memory} {cell old out back o : Word} {E : EvalCall}
  {mine temp : List (Word × Nat)} {k n room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {g : Nat → Word} {u : State} {post : State → Prop} {v : Int}

/-- The slots of the function miss the state. -/
private theorem writerSlots_gap : ∀ o ∈ writerSlots, ∀ y ∈ stageSlots, SlotsApart o y := by decide

/-- They are below the stack pointer. -/
private theorem writerSlots_low : ∀ o ∈ writerSlots,
    Beneath o ∧ (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide

/-- A small number becomes a byte vector in a slot of the frame. -/
theorem Stage.serializeCall (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E) (place : InBody (o, 24))
    (level : o.toNat % 8 = 0) (free : ∀ z ∈ stageSlots, SlotsApart (o, 24) z)
    (h : Stage H S base start E mine (k + 4) u.mem n old room last out cap rows temp)
    (call : Calling E.sp g m coreRV64ScriptNumBase back u) (even : back.toNat % 2 = 0)
    (at_ : u.regs 10 = E.sp + o)
    (value : u.regs 11 = BitVec.ofInt 64 v) (small : v.natAbs < 2 ^ 32)
    (next : ∀ w d c, CallSite E.sp g back w → ByteVector w.mem (E.sp + o) d c (encode v) →
      BodyKept E (o, 24) u.mem w.mem →
      Stage H S base start E mine k w.mem n old room last out cap rows
        (scriptBlocks d c ++ temp) → Served p lib post w) : Served p lib post u := by
  have room' := fixed.frame.room fixed.ses
  -- the epilogue
  have leave (g' : Nat → Word) (same : ∀ j ∈ 2 :: saved, g' j = u.regs j) :
      NumberDone p H lib post S base start cell E mine k n old room last out cap rows temp g'
        (readLE base cell 8) back o u.mem (encode v) := by
    intro w d c header b written stage
    obtain ⟨pcW, r, m0⟩ := w
    obtain ⟨pc, ⟨x, held⟩, first, end_, stop⟩ := header
    dsimp only at *
    subst pc
    obtain ⟨r2, r3, r4, -, -, -, -, -, r23⟩ := digits_all held
    obtain ⟨t, path, pc, kept, mem⟩ := writerLeave (numeric.writer fixed.ses stage.work) room'
      (fixed.frame.seen fixed.ses stage.work) r2 r3 r4 r23 even b.words
      ((same 2 (by decide)).trans call.top)
    have := written.small
    refine .code path (next t d c ⟨pc, (kept 2 (by decide)).trans ((same 2 (by decide)).trans
      call.top), fun j mem => (kept j (List.mem_cons_of_mem _ mem)).trans
        ((same j (List.mem_cons_of_mem _ mem)).trans (call.kept j mem))⟩ (mem ▸
      ⟨first, end_, stop, written.fits, by omega, written.null, written.data⟩) (mem ▸ b.frame)
      (mem ▸ stage))
  obtain ⟨pc, r, m0⟩ := u
  obtain ⟨rfl, mem, link, top, kept⟩ := call
  dsimp only at *
  have own {t : Memory} (keep : Changes (spots E.sp writerSlots) m0 t) :
      BodyKept E (o, 24) m0 t :=
    h.bodyKept fixed (.changes keep (fixed.frame.owned h.work fun o mem =>
      (writerSlots_low o mem).2)) fun r mem => by
        obtain ⟨q, own, rfl⟩ := List.mem_map.mp mem
        exact .inr (.inr ⟨q, rfl, .inr (writerSlots_low q own).1⟩)
  have noBlock : scriptBlocks (0 : Word) 0 = [] := by simp [scriptBlocks]
  have linked := numeric.writer fixed.ses h.work
  have seen := fixed.frame.seen fixed.ses h.work
  by_cases none : v = 0
  · subst none
    obtain ⟨t, path, pc, r10, top1, gp, tp, r18, r23, keep, saved1⟩ := writerZero linked room' seen
      top link at_ (value.trans (by decide))
    have stage1 := h.changes fixed keep writerSlots_gap fun o mem => (writerSlots_low o mem).2
    obtain ⟨pcT, r1, m1⟩ := t
    dsimp only at *
    subst pc
    obtain ⟨w, path2, pc, regs, keep2, first, end_, stop⟩ := writerEmpty
      (numeric.writer fixed.ses stage1.work) r10
      (span_part fixed.ses.write (fixed.frame.slot o 24 place.fit) fixed.ses.gap)
      (result_even fixed level)
    have fit : ∀ q ∈ [(o, 24)], (q.1 + 65776#64).toNat + q.2 ≤ 67520 :=
      List.forall_mem_singleton.mpr place.fit
    have keep' : H.Keeps (spots E.sp [(o, 24)]) m1 w.mem :=
      .changes keep2 (fixed.frame.owned stage1.work fit)
    have b := stage1.headerKept (g := r) fixed place ⟨saved1, own keep⟩ keep' fun r mem =>
      .inr (List.mem_singleton.mp mem)
    have stage2 := stage1.changes (os := [(o, 24)]) fixed keep2
      (List.forall_mem_singleton.mpr free) fit
    obtain ⟨t, path3, pc3, kept3, mem3⟩ := writerLeave (g := r) (r := w.regs)
      (numeric.writer fixed.ses stage2.work) room' (fixed.frame.seen fixed.ses stage2.work)
      ((congrFun regs 2).trans top1) ((congrFun regs 3).trans gp) ((congrFun regs 4).trans tp)
      ((congrFun regs 23).trans r23) even b.words top
    rw [← pc] at path3
    refine .code ((path.trans path2).trans path3) (next t 0 0 ⟨pc3, (kept3 2 (by decide)).trans top,
      fun j mem => (kept3 j (List.mem_cons_of_mem _ mem)).trans (kept j mem)⟩ (mem3 ▸
        ⟨first, by rw [end_]; simp [word, encode], by rw [stop]; decide, by simp [encode],
          by decide, by simp, by simp [ShaReply.argument, word, encode]⟩) (mem3 ▸ b.frame) ?_)
    rw [noBlock, mem3]
    exact stage2.fewer
  · obtain ⟨t, path, pc, held, nine, max, keep, saved1⟩ := writerStart linked room' seen top link
      at_ value small none
    have stage1 := h.changes fixed keep writerSlots_gap fun o mem => (writerSlots_low o mem).2
    refine .code path (Stage.numberLoop (d := 0) (cap := 0) (digits := []) (z := (o, 24)) numeric
      fixed place (by rw [noBlock]; exact stage1) ⟨saved1, own keep⟩
      ⟨by simp [ShaReply.argument, word], by simp, by decide, by simp⟩
      (Int.natAbs_ne_zero.mpr none) (small.trans_le (by decide)) (by decide) pc held nine max
      fun t d c pc held written b stage =>
        stage.numberEnd numeric fixed place level free b none small written pc held
          (leave r fun _ _ => rfl))

end BtcLean.Impl.ISA.RV64.CoreEval
