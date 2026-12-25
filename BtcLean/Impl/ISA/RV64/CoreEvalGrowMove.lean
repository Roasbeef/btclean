import BtcLean.Impl.ISA.RV64.CoreEvalGrowItem

/-!
  # The old headers in a grown script stack on RV64

  The headers move to the new block one by one. The old block then goes
  back to the allocator, if there was one. The three pointers of the stack
  are stored last.

  Checked claims:
  * Every old header is in the new block before the release.
  * The release names the old block and its exact size.
  * The stack header describes the new block and one more element.
  * The function returns to its caller with the saved registers.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core (Relocated)
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open X86 (Slots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp vec out cell array place a back guard : Word} {n len : Nat}

private theorem headerIndex : ∀ k < 1152,
    ((word (24 * k) >>> 3 * spanThird) <<< 3) >>> 3 + 1#64 = word (k + 1) := by
  decide +kernel

/-- The number of old headers, computed from the last one. -/
private theorem lastHeader (some : 0 < n) (small : n ≤ 1152) :
    ((((out + (word (24 * n) + (18446744073709551592#64 + -out))) >>> 3 * spanThird) <<< 3) >>> 3 +
      1#64) = word n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have back : out + (word (24 * (k + 1)) + (18446744073709551592#64 + -out)) = word (24 * k) := by
    rw [← BitVec.add_assoc (word _), BitVec.add_comm (word _ + _), ← BitVec.add_assoc,
      BitVec.add_right_neg, BitVec.zero_add, Nat.mul_succ, ← X86.Counts.add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [back]
  exact headerIndex k (by omega)

/-- Without old headers the loop and the release are skipped. -/
theorem moveNone (linked : Linked p m) (hold : GrowHold sp vec 0 cell 0 g r)
    (r20 : r 20 = array) (r23 : r 23 = place) (r24 : r 24 = a) (r25 : r 25 = word len)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0) :
    CheckedArrives p ⟨growEntry + 196, r, m⟩ (fun t =>
      GrowHold sp vec 0 cell 0 g t.regs ∧ t.regs 20 = array ∧ t.regs 23 = array + word 24 ∧
      t.pc = growEntry + 356 ∧ t.mem = storeLE 8 m (place + 8#64) (a + word len)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r21, r22, r27⟩ := hold.all
  rw [show (0 : Word) + word (24 * 0) = 0#64 from rfl] at r8 r22
  rv_steps 5 linked ex w8 [r20, r23, r24, r25, r8, r18, r22, beq_self_eq_true] 356
  exact ⟨_, .refl, hold.keep (by simp [put_apply]), r20, rfl, rfl, rfl⟩

/-- The loop is entered with both cursors at the first header. -/
theorem moveSome (linked : Linked p m) (hold : GrowHold sp vec out cell n g r)
    (r20 : r 20 = array) (r23 : r 23 = place) (r24 : r 24 = a) (r25 : r 25 = word len)
    (write : Span p.writable place 24) (even : place.toNat % 8 = 0) (some : 0 < n)
    (small : n ≤ 1152) :
    CheckedArrives p ⟨growEntry + 196, r, m⟩ (fun t => t.pc = growEntry + 210 ∧
      StackCopy.Moving sp cell out (out + word (24 * n)) (word (grown n)) array out array
        (put g 10 vec) t.regs ∧
      t.mem = storeLE 8 m (place + 8#64) (a + word len)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r21, r22, r27⟩ := hold.all
  have ends := X86.Counts.differ out (n := 24 * n) (by omega) (by omega)
  have ends' : (out == out + word (24 * n)) = false := by rwa [Bool.beq_comm]
  rv_steps 3 linked ex w8 [r20, r23, r24, r25, r8, r18, r22, ends'] 210
  exact ⟨_, .refl, rfl, by
    simp [StackCopy.Moving, StackCopy.Kept, put_apply, r2, r3, r4, r8, r9, r18, r19, r20, r21, r22,
      r27], rfl⟩

/-- After the loop the old block is released. -/
theorem moveRelease (linked : Linked p m)
    (moving : StackCopy.Moving sp cell out (out + word (24 * n)) (word (grown n)) array
      (out + word (24 * n)) (array + word (24 * n)) (put g 10 vec) r)
    (some : 0 < n) (small : n ≤ 1152) (nonnull : out ≠ 0)
    (span : readLE m spanAt 8 = spanThird) (spanRead : DataAccess p.readable spanAt 8)
    (access : Span p.readable vec 24) (even : vec.toNat % 8 = 0)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 230, r, m⟩ (fun t =>
      GrowHold sp vec out cell n g t.regs ∧ t.regs 20 = array ∧
      t.regs 23 = array + word (24 * (n + 1)) ∧
      t.pc = (HeapService.delete).base ∧ t.regs 1 = growEntry + 356 ∧ t.mem = m ∧
      t.regs 10 = out ∧ t.regs 11 = word (24 * n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  obtain ⟨⟨r2, r3, r4, r21, r27⟩, r8, r9, r18, r19, r20, r22, r15, r14⟩ := moving
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at r3 r4 r27 r19
  have a16 := field_access access even 16#64 8 (by decide) (by decide)
  have null : (out == 0#64) = false := by simpa using nonnull
  have at1 : coreRV64StackCopyBase + 3107794#64 = spanAt := by decide
  rv_steps 3 linked ex a16 [r8, r18, r19, r20, r22, at1, span, null, stop, beq_self_eq_true,
    X86.Counts.distance, lastHeader some small, tripled n]
  refine ⟨_, .refl, ?_, r20, ?_, by dsimp only [HeapService.base]; decide, rfl, rfl, rfl, rfl⟩
  · simp [GrowHold, growLive, put_apply, r2, r3, r4, r8, r9, r18, r19, r21, r22, r27]
  · change word (24 * n) + (array + word 24) = _
    rw [BitVec.add_comm, BitVec.add_assoc, X86.Counts.add]
    exact congrArg (array + word ·) (by omega)

/-- The three pointers of the stack are stored. The epilogue checks the
guard and restores the caller's registers. -/
theorem growLeave (linked : Linked p m) (room : Room p 4096 112 0 sp)
    (hold : GrowHold sp vec out cell n g r) (r20 : r 20 = array) (r23 : r 23 = place)
    (write : Span p.writable vec 24) (even : vec.toNat % 8 = 0)
    (away : Apart (sp - BitVec.ofNat 64 4096, 4096 + 112) (vec, 24))
    (tls : DataAccess p.readable cell 8) (canary : readLE m cell 8 = guard)
    (gap : Apart (vec, 24) (cell, 8))
    (words : Slots m sp (growSaved g guard back)) (evenBack : back.toNat % 2 = 0) :
    CheckedArrives p ⟨growEntry + 356, r, m⟩ (fun t => CallSite (sp + 112#64) g back t ∧
      Changes [(vec, 24)] m t.mem ∧ readLE t.mem vec 8 = array ∧
      readLE t.mem (vec + 8#64) 8 = place ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * grown n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have w8 := field_access write even 8#64 8 (by decide) (by decide)
  have w16 := field_access write even 16#64 8 (by decide) (by decide)
  have w0 := first_access write even 8 (by decide) (by decide)
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r21, r22, r27⟩ := hold.all
  rv_steps 3 linked ex room [r2, r9, r19, r20, r21, r23]
  have times := tripled (grown n)
  rw [times] at linked ⊢
  have built : Changes [(vec, 24)] m (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) := by rv_fields
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) vec 8 = array := by
    rv_norm [r20]
  have two : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) (vec + 8#64) 8 = place := by
    rv_norm [r20]
  have three : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64)
      (word (24 * grown n) + array)) vec array) (vec + 8#64) place) (vec + 16#64) 8 =
        array + word (24 * grown n) := by
    rv_norm [r20]
    exact BitVec.add_comm _ _
  generalize storeLE 8 (storeLE 8 (storeLE 8 m (vec + 16#64) (word (24 * grown n) + array)) vec
    array) (vec + 8#64) place = heap at *
  have canary' := (built.read (Clear.apart (r := (cell, 8))
    (List.forall_mem_singleton.mpr gap))).trans canary
  have low : Part (sp + 8#64, 104) (sp - BitVec.ofNat 64 4096, 4096 + 112) := by
    have fit : (8#64 + 4096#64 : Word).toNat + 104 ≤ 4096 + 112 := by decide
    have := Part.at_ (s := (sp - 4096#64, 4096 + 112)) (8#64 + 4096#64) 104 fit
    rwa [show sp - 4096#64 + (8#64 + 4096#64) = sp + 8#64 by bv_omega] at this
  have words' := words.changes built (lo := 8#64) (n := 104) (Clear.apart (r := (sp + 8#64, 104))
    (List.forall_mem_singleton.mpr (away.symm.mono_right low))) (by simp [growSaved])
  simp only [Slots, growSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at words'
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12, w13, -⟩ := words'
  rv_steps 2 linked ex room [r2, r21, canary', w1, w2, w3, w4, w5, w6, w7, w8', w9, w10, w11, w12,
    w13, bne, BitVec.xor_self, beq_self_eq_true]
  exact ⟨_, .refl, ⟨even_link evenBack, rfl, by simp [saved, put_apply, r3, r4, r27]⟩, built, one,
    two, three⟩

end BtcLean.Impl.ISA.RV64.CoreEval
