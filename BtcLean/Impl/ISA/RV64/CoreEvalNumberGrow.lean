import BtcLean.Impl.ISA.RV64.CoreEvalCallSlots
import BtcLean.Impl.ISA.RV64.CoreEvalNumberEndCode

/-!
  # A larger block for the bytes of a script number on RV64

  The two places that append a byte to a full block call the same three
  library functions in the same order. One theorem follows the storage
  through both.

  Checked claims:
  * The new block holds the old bytes and the new one.
  * The old block is released, and the state of EvalScript is kept.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend
open StackBlock (spots)
open X86 (Slots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out d b1 b2 b3 guard back : Word} {E : EvalCall}
  {mine temp rs : List (Word × Nat)} {k n len room cap : Nat} {last digits : List UInt8}
  {rows : List StackRow} {q g : Nat → Word} {u : State} {post : State → Prop} {byte : UInt8}
  {z : Word × Nat} {Q : Word → State → Prop}

/-- The slots that change during the calls of the function. -/
def innerSlots : List (Word × Nat) := lowSlot 18446744073709551472#64 :: pointerSlots

/-- They are below the stack pointer. -/
theorem innerSlots_low : ∀ o ∈ innerSlots, Beneath o ∧ (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by
  decide

/-- The pointer copies hold no state. -/
theorem pointerSlots_gap : ∀ o ∈ pointerSlots, ∀ y ∈ stageSlots, SlotsApart o y := by decide

/-- They are in the frame. -/
theorem pointerSlots_fit : ∀ o ∈ pointerSlots, (o.1 + 65776#64).toNat + o.2 ≤ 67520 := by decide

/-- The saved words are below the stack pointer and in none of these slots. -/
theorem writerSaved_low (g : Nat → Word) (guard back : Word) : ∀ v ∈ writerSaved g guard back,
    (Beneath (v.1, 8) ∧ (v.1 + 65776#64).toNat + 8 ≤ 67520) ∧
      ∀ o ∈ innerSlots, SlotsApart o (v.1, 8) := by
  simp only [writerSaved, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> decide

/-- What holds between two calls: the saved words and the slots of the body
are unchanged. -/
structure CallKept (E : EvalCall) (z : Word × Nat) (vals : List (Word × Word)) (m heap : Memory) :
    Prop where
  /-- The listed words. -/
  words : Slots heap E.sp vals
  /-- The frame of EvalScript. -/
  frame : BodyKept E z m heap

/-- A step in the slots of the function and outside the frame. -/
theorem Stage.callKept {m0 : Memory} (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows temp) (up : InBody z)
    (b : CallKept E z (writerSaved g guard back) m0 m) (keep : H.Keeps rs m heap)
    (each : ∀ r ∈ rs, Apart r S ∨ ∃ o ∈ innerSlots, r = (E.sp + o.1, o.2)) :
    CallKept E z (writerSaved g guard back) m0 heap := by
  refine ⟨h.savedKept fixed b.words keep up (fun v mem => (writerSaved_low _ _ _ v mem).1)
    fun r mem => ?_, b.frame.trans (h.bodyKept fixed keep fun r mem => ?_)⟩
  · rcases each r mem with away | ⟨o, own, eq⟩
    · exact .inl away
    · exact .inr (.inr ⟨o, eq, .inr fun v mem' => (writerSaved_low _ _ _ v mem').2 o own⟩)
  · rcases each r mem with away | ⟨o, own, eq⟩
    · exact .inl away
    · exact .inr (.inr ⟨o, eq, .inr (innerSlots_low o own).1⟩)

/-- A byte is appended to a full block. -/
theorem Stage.growByte (numeric : Numeric p H S base)
    (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap rows
      (scriptBlocks d len ++ temp)) (up : InBody z) {m0 : Memory}
    (b : CallKept E z (writerSaved g guard back) m0 u.mem)
    (data : ShaReply.argument u.mem d (word len) = digits)
    (size : digits.length = len) (limit : len ≤ 4)
    (call : Calling (E.sp + 18446744073709551472#64) q u.mem (HeapService.new).base b1 u)
    (even : b1.toNat % 2 = 0 ∧ b2.toNat % 2 = 0 ∧ b3.toNat % 2 = 0)
    (count : u.regs 10 = word (grown len)) (code : GrowthCode p E.sp d len byte q b1 b2 b3 Q)
    (next : ∀ new t, Q new t → new ≠ 0 → CallKept E z (writerSaved g guard back) m0 t.mem →
      ShaReply.argument t.mem new (word (len + 1)) = digits ++ [byte] →
      Stage H S base start E mine k t.mem n old room last out cap rows
        (scriptBlocks new (grown len) ++ temp) → Served p lib post t) : Served p lib post u := by
  have big : len < grown len ∧ grown len ≤ 8 := by unfold grown; omega
  have inner : Inner 18446744073709551472#64 := by decide
  have inFrame {o : Word × Nat} (mem : o ∈ innerSlots) : Part (E.sp + o.1, o.2) S :=
    fixed.frame.slot _ _ (innerSlots_low o mem).2
  have copied {r : Word × Nat} (mem : r ∈ spots E.sp pointerSlots) :
      ∃ o ∈ innerSlots, r = (E.sp + o.1, o.2) := by
    obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
    exact ⟨o, List.mem_cons_of_mem _ own, rfl⟩
  have lower {r : Word × Nat} (mem : r ∈ spots E.sp [lowSlot 18446744073709551472#64]) :
      ∃ o ∈ innerSlots, r = (E.sp + o.1, o.2) :=
    ⟨_, List.mem_cons_self, List.mem_singleton.mp mem⟩
  refine h.createIn inner fixed call even.1 count (by omega) (by unfold heapLimit; omega)
    fun w site effect stage2 => ?_
  have nonnull := effect.nonzero
  have keepW := effect.keeps
  have b2' := h.callKept fixed up b keepW fun r mem => .inr (lower mem)
  have linked := numeric.writer fixed.ses stage2.work
  obtain ⟨new, at_⟩ : ∃ x, x = w.regs 10 := ⟨_, rfl⟩
  have own : (new, grown len) ∈ (new, grown len) :: (scriptBlocks d len ++ temp) :=
    List.mem_cons_self
  rw [← at_] at stage2 nonnull
  have newS : Apart (new, grown len) S := stage2.tempAway own
  have pointAt : Part (new + word len, 1) (new, grown len) := by
    refine Part.at_ (s := (new, grown len)) (word len) 1 ?_
    rw [X86.Counts.value (by omega)]
    dsimp only
    omega
  have listed {b : Word × Nat} (mem : b ∈ (new, grown len) :: (scriptBlocks d len ++ temp)) :
      b ∈ stageBlocks old room out cap rows
        ((new, grown len) :: (scriptBlocks d len ++ temp)) ++ mine :=
    List.mem_append_left _ (by simp only [stageBlocks, List.mem_append]; exact .inr (.inr mem))
  have write : Span p.writable (new + word len) 1 :=
    fixed.ses.writable stage2.work (r := (_, _)) ⟨_, List.mem_cons_of_mem _ (listed own), pointAt⟩
  have awayFrame : Apart (E.sp - BitVec.ofNat 64 65776, 67520) (new + word len, 1) :=
    ((newS.mono pointAt).mono_right fixed.frame.inside).symm
  -- the old block
  have older {r : Word × Nat} (mem : r ∈ scriptBlocks d len) :
      Apart (new, grown len) r ∧ Apart r S := by
    have pairs := (List.pairwise_append.mp stage2.work.apart).1
    have tail := (List.pairwise_append.mp (List.pairwise_append.mp pairs).2.1).2.1
    exact ⟨(List.pairwise_cons.mp tail).1 r (List.mem_append_left _ mem),
      stage2.tempAway (List.mem_cons_of_mem _ (List.mem_append_left _ mem))⟩
  have data2 := h.tempData (a := d) (c := len) (bytes := digits)
    (fun b mem => List.mem_append_left _ mem) size.le (by omega) keepW (fun r mem b mem' => by
      obtain ⟨o, own, rfl⟩ := lower mem
      exact ((h.tempAway (List.mem_append_left _ mem')).mono_right (inFrame own)).symm)
      (size.symm ▸ data)
  -- the new byte
  obtain ⟨t, path, keep, stored, rest⟩ := code w site linked (at_ ▸ write) (at_ ▸ awayFrame)
  rw [← at_] at keep stored rest
  have wide : Changes ((new, grown len) :: spots E.sp pointerSlots) w.mem t.mem := keep.parts
    (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, pointAt⟩,
      fun r mem => ⟨r, List.mem_cons_of_mem _ mem, .refl⟩⟩)
  have stage3 := stage2.fill (os := pointerSlots) fixed wide pointerSlots_gap pointerSlots_fit
  have keepT : H.Keeps ((new, grown len) :: spots E.sp pointerSlots) w.mem t.mem := .changes wide
    (List.forall_mem_cons.mpr ⟨stage2.tempOwned own, fun r mem => by
      obtain ⟨o, own, rfl⟩ := copied mem
      exact stage2.work.owned ⟨S, List.mem_cons_self, inFrame own⟩⟩)
  have b3' := stage2.callKept fixed up b2' keepT
    (List.forall_mem_cons.mpr ⟨.inl newS, fun r mem => .inr (copied mem)⟩)
  refine .code path ?_
  by_cases zero : len = 0
  · rw [ite_eq_left zero] at rest
    obtain rfl : digits = [] := List.length_eq_zero_iff.mp (size.trans zero)
    subst zero
    refine next new t rest nonnull b3' ?_ (by
      rw [blocks_some (by omega)]
      simpa [scriptBlocks] using stage3)
    exact slice_snoc (m := t.mem) (by decide) (by simp [ShaReply.argument, word])
      (fun _ _ => rfl) stored
  rw [ite_eq_right zero] at rest
  obtain ⟨q2, call2, dst, src, amount, rest⟩ := rest
  have oldBlock : (d, len) ∈ scriptBlocks d len := by simp [blocks_some zero]
  have oldTemp : (d, len) ∈ (new, grown len) :: (scriptBlocks d len ++ temp) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ oldBlock)
  have data3 := stage2.tempData (a := d) (c := len) (bytes := digits)
    (fun b mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) size.le (by omega) keepT
    (List.forall_mem_cons.mpr ⟨fun b mem => (older mem).1, fun r mem b mem' => by
      obtain ⟨o, own, rfl⟩ := copied mem
      exact ((older mem').2.mono_right (inFrame own)).symm⟩) data2
  rw [size] at data3
  have readOld : Span p.readable d len := fixed.ses.readable stage2.work (r := (d, len))
    ⟨_, List.mem_cons_of_mem _ (listed oldTemp), .refl⟩
  refine stage3.copyIn inner fixed call2 even.2.1
    (by omega) big.1.le dst src amount readOld (older oldBlock).2.symm fun v site2 v0 keepV dataV
      stage4 => ?_
  have headPart : Part (new, len) (new, grown len) := Part.head big.1.le
  have eachV : ∀ r ∈ (new, len) :: spots E.sp [lowSlot 18446744073709551472#64], Apart r S ∨
      ∃ o ∈ innerSlots, r = (E.sp + o.1, o.2) :=
    List.forall_mem_cons.mpr ⟨.inl (newS.mono headPart), fun r mem => .inr (lower mem)⟩
  have keepV' : H.Keeps ((new, len) :: spots E.sp [lowSlot 18446744073709551472#64]) t.mem v.mem :=
    .changes keepV (List.forall_mem_cons.mpr
      ⟨(stage3.tempOwned own).head _ big.1.le, List.forall_mem_singleton.mpr
        (stage3.work.owned ⟨S, List.mem_cons_self, inFrame List.mem_cons_self⟩)⟩)
  have b4 := stage3.callKept fixed up b3' keepV' eachV
  have behind : Apart (new + word len, 1) (new, len) :=
    Apart.behind (word len) (by rw [X86.Counts.value (by omega)]) (by
      rw [X86.Counts.value (by omega)]
      omega)
  have storedV : v.mem (new + word len) = byte.toBitVec := by
    refine Eq.trans ?_ stored
    have := keepV.byte (a := new + word len) (n := 1) (i := 0) (Clear.apart
      (r := (new + word len, 1)) (List.forall_mem_cons.mpr ⟨behind.symm,
        List.forall_mem_singleton.mpr (((newS.mono pointAt).mono_right
          (inFrame List.mem_cons_self)).symm)⟩)) (by decide)
    simpa [word] using this
  have all : ShaReply.argument v.mem new (word (digits ++ [byte]).length) = digits ++ [byte] := by
    rw [List.length_append, List.length_singleton, size]
    exact slice_snoc (m := v.mem) (by omega) (dataV.trans data3) (fun _ _ => rfl) storedV
  -- the old block is released
  obtain ⟨t2, path2, q3, same2, call3, dst3, amount3, rest⟩ := rest v site2
    (numeric.writer fixed.ses stage4.work)
  have stage5 := (same2 ▸ stage4).reorder (temp' := (d, len) :: (new, grown len) :: temp) (by
    rw [blocks_some zero]
    exact List.Perm.swap _ _ _)
  refine .code path2 (stage5.destroyIn inner fixed call3 even.2.2 dst3 amount3 (by omega)
    fun x site3 keepX stage6 => ?_)
  have eachX : ∀ r ∈ (d, len) :: spots E.sp [lowSlot 18446744073709551472#64], Apart r S ∨
      ∃ o ∈ innerSlots, r = (E.sp + o.1, o.2) :=
    List.forall_mem_cons.mpr ⟨.inl (older oldBlock).2, fun r mem => .inr (lower mem)⟩
  have b6 := stage5.callKept fixed up (same2 ▸ b4) keepX eachX
  obtain ⟨t3, path3, keep3, done⟩ := rest x site3 (numeric.writer fixed.ses stage6.work)
  have stage7 := stage6.changes fixed keep3 pointerSlots_gap pointerSlots_fit
  have owned6 : ∀ r ∈ spots E.sp pointerSlots, H.Owned x.mem r.1 r.2 := fun r mem => by
    obtain ⟨o, own, rfl⟩ := copied mem
    exact stage6.work.owned ⟨S, List.mem_cons_self, inFrame own⟩
  have b7 := stage6.callKept fixed up b6 (.changes keep3 owned6) fun r mem => .inr (copied mem)
  -- the contents of the new block stay
  have only : scriptBlocks new (grown len) = [(new, grown len)] := blocks_some (by omega)
  have fitsAll : (digits ++ [byte]).length ≤ grown len := by
    rw [List.length_append, List.length_singleton, size]
    omega
  have missed {r : Word × Nat} (mem : ∃ o ∈ innerSlots, r = (E.sp + o.1, o.2)) :
      ∀ b ∈ scriptBlocks new (grown len), Apart r b := by
    obtain ⟨o, own, rfl⟩ := mem
    rw [only]
    exact List.forall_mem_singleton.mpr (newS.mono_right (inFrame own)).symm
  have inTemp {more : List (Word × Nat)} :
      ∀ b ∈ scriptBlocks new (grown len), b ∈ (new, grown len) :: more := by
    rw [only]
    exact List.forall_mem_singleton.mpr List.mem_cons_self
  have data6 := stage5.tempData (a := new) (c := grown len)
    (fun b mem => List.mem_cons_of_mem _ (inTemp b mem)) fitsAll (by omega) keepX
    (List.forall_mem_cons.mpr
      ⟨by rw [only]; exact List.forall_mem_singleton.mpr (older oldBlock).1.symm,
        fun r mem => missed (lower mem)⟩) (same2 ▸ all)
  have data7 := stage6.tempData inTemp fitsAll (by omega) (.changes keep3 owned6)
    (fun r mem => missed (copied mem)) data6
  rw [List.length_append, List.length_singleton, size] at data7
  exact .code path3 (next new t3 done nonnull b7 data7 (only ▸ stage7))

end BtcLean.Impl.ISA.RV64.CoreEval
