import BtcLean.Impl.ISA.RV64.CoreEvalFullItem
import BtcLean.Impl.ISA.RV64.CoreEvalGrowFill
import BtcLean.Impl.ISA.RV64.CoreEvalInsertCode
import BtcLean.Impl.ISA.RV64.CoreEvalMoveLoop
import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps

/-!
  # Moving the old headers in the push function on RV64

  All old headers move to the start of the new block, in front of the new
  header. The old block then goes back to the allocator.

  Checked claims:
  * Every old header is in the new block before the release.
  * The release names the old block and its exact size.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp vec out item cell array a : Word} {n len : Nat}

/-- One round of the loop. -/
private theorem fullRound (ex : TextAccess p coreRV64StackPushBase coreRV64StackPush.size) :
    MoveRound p coreRV64StackPushBase coreRV64StackPush 346 366 (g 8) g := by
  intro m r src dest linked held read evenSrc write evenDest
  obtain ⟨kept, r15, r14⟩ := held
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at kept
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  obtain ⟨s0, s8, s16⟩ := rowFields read evenSrc
  obtain ⟨w0, w8, w16⟩ := rowFields write evenDest
  rv_steps 4 linked ex w0 [r15, r14, r8]
  rv_round_done src (g 8) [r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27]

/-- The registers during the release. -/
def fullFreed (g : Nat → Word) (out vec cell item : Word) (n len : Nat) (array a : Word) :
    Nat → Word :=
  put (put (fullFilled g out vec cell item n len array a) 8 (array + word (24 * (n + 1)))) 22
    (a + word len)

/-- The new block and the headers after the loop. -/
private theorem fullLoop (code : ∀ heap, Changes [(array, 24 * (n + 1))] m heap →
      StackHelpers p heap) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = fullFilled g out vec cell item n len array a j) (some : 0 < n)
    (small : n ≤ 4000256) (evenArray : array.toNat % 8 = 0) (evenOut : out.toNat % 8 = 0)
    (fill : Span p.writable array (24 * (n + 1))) (read : Span p.readable out (24 * n))
    (apart : DisjointRead array (24 * (n + 1)) out (24 * n)) :
    CheckedArrives p ⟨coreRV64StackPushBase + 332, r, m⟩ (fun t =>
      t.pc = coreRV64StackPushBase + 366 ∧
      Cursors (put (put (fullFilled g out vec cell item n len array a) 22 (a + word len)) 2 sp)
        (out + word (24 * n)) (array + word (24 * n)) t.regs ∧
      Relocated (storeLE 8 m (array + word (24 * n) + 8#64) (a + word len)) t.mem out array n) := by
  have linked := (code m .refl .push).1
  have ex := (code m .refl .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [saved_all] at kept
  simp only [fullFilled, fullInner, fullOuter, put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  have place : Span p.writable (array + word (24 * n)) 24 := fill.field (24 * n) 24 (by omega)
  have w8 := field_access place (header_even evenArray n) 8#64 8 (by decide) (by decide)
  rw [BitVec.add_assoc] at w8
  have ends := X86.Counts.differ out (n := 24 * n) (by omega) (by omega)
  refine CheckedArrives.andThen (mid := fun t => t.pc = coreRV64StackPushBase + 346 ∧
    Cursors (put (put (fullFilled g out vec cell item n len array a) 22 (a + word len)) 2 sp)
      out array t.regs ∧
    t.mem = storeLE 8 m (array + word (24 * n) + 8#64) (a + word len)) ?_ ?_
  · rv_steps 3 linked ex w8 [r8, r20, r21, r22, r23, r24, ends] 346
    refine ⟨_, .refl, rfl, ⟨?_, by simp [put_apply], by simp [put_apply]⟩, rfl⟩
    simp [saved, put_apply, fullFilled, fullInner, fullOuter, *]
  rintro ⟨pc1, r1, m1⟩ path1 ⟨pcE, held, mem1⟩
  dsimp only at pcE held mem1
  subst pcE
  have linked1 := path1.mapped linked ex.2
  have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
  obtain ⟨t, path, pc, cursors, done⟩ := moveAll (m := m1) (heap := m1) (regs := r1) (i := 0)
    (fullRound (g := put (put (fullFilled g out vec cell item n len array a) 22 (a + word len)) 2
      sp) ex) linked1 ex read evenOut
    (by simpa using fill.field 0 (24 * n) (by omega)) evenArray
    (by simpa using apart.storeField 0 (24 * n) (by omega)) small some
    (by simp [put_apply, fullFilled, fullInner, fullOuter]) ⟨fun _ _ _ => rfl, by simp⟩
    (by rw [zero, zero]; exact held)
  refine ⟨t, path, pc, ?_, mem1 ▸ done⟩
  have stop : put (put (fullFilled g out vec cell item n len array a) 22 (a + word len)) 2 sp 8 =
      out + word (24 * n) := by simp [put_apply, fullFilled, fullInner, fullOuter]
  exact stop ▸ cursors

/-- From the new element to the state without the old block. -/
theorem fullMove (code : ∀ heap, Changes [(array, 24 * (n + 1))] m heap →
      StackHelpers p heap ∧ readLE heap spanAt 8 = spanThird)
    (spanRead : DataAccess p.readable spanAt 8) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = fullFilled g out vec cell item n len array a j)
    (small : n ≤ 4000256) (evenArray : array.toNat % 8 = 0) (evenOut : out.toNat % 8 = 0)
    (evenVec : vec.toNat % 8 = 0)
    (fill : Span p.writable array (24 * (n + 1))) (read : Span p.readable out (24 * n))
    (apart : DisjointRead array (24 * (n + 1)) out (24 * n)) (null : n = 0 ↔ out = 0)
    (access : Span p.readable vec 24) (gap : DisjointRead array (24 * (n + 1)) (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨coreRV64StackPushBase + 332, r, m⟩ (fun t =>
      Parted (storeLE 8 m (array + word (24 * n) + 8#64) (a + word len)) t.mem out array n n ∧
      if n = 0 then CallSite sp (fullFreed g out vec cell item n len array a)
        (coreRV64StackPushBase + 426) t
      else Calling sp (fullFreed g out vec cell item n len array a) t.mem (HeapService.delete).base
        (coreRV64StackPushBase + 426) t ∧ t.regs 10 = out ∧ t.regs 11 = word (24 * n)) := by
  have next : array + word (24 * n) + 24#64 = array + word (24 * (n + 1)) :=
    Relocated.advanceSlot array n
  by_cases none : n = 0
  · subst none
    obtain rfl := null.mp rfl
    have linked := ((code m .refl).1 .push).1
    have ex := ((code m .refl).1 .push).2
    simp only [Helper.base, Helper.image] at linked ex
    rw [saved_all] at kept
    simp only [fullFilled, fullInner, fullOuter, put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept
    obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
    have place : Span p.writable (array + word (24 * 0)) 24 := fill.field 0 24 (by omega)
    have w8 := field_access place (header_even evenArray 0) 8#64 8 (by decide) (by decide)
    rw [BitVec.add_assoc] at w8
    have zero : (0 : Word) + word (24 * 0) = 0#64 := rfl
    rw [zero] at r8
    rv_steps 4 linked ex w8 [r8, r20, r21, r22, r23, r24, beq_self_eq_true] 426
    refine ⟨_, .refl, ⟨_, ⟨fun _ _ _ => rfl, by simp⟩, fun _ _ _ => rfl, by simp⟩, ?_⟩
    refine ⟨rfl, by simp [put_apply, top], ?_⟩
    simp [saved, put_apply, fullFreed, fullFilled, fullInner, fullOuter, word, *]
  refine CheckedArrives.andThen (fullLoop (fun heap keep => (code heap keep).1) top kept (by omega)
    small evenArray evenOut fill read apart) ?_
  rintro ⟨pc1, r1, m1⟩ path1 ⟨pcE, held, moved⟩
  dsimp only at pcE held moved
  subst pcE
  have field : array + word (24 * n) + 8#64 = array + BitVec.ofNat 64 (24 * n + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have head : Part (array + word (24 * n), 24) (array, 24 * (n + 1)) := by
    refine Part.at_ (s := (array, 24 * (n + 1))) (word (24 * n)) 24 ?_
    rw [X86.Counts.value (by omega)]
    dsimp only
    omega
  have keep : Changes [(array, 24 * (n + 1))] m m1 := by
    refine ((Changes.store (List.mem_singleton_self (array + word (24 * n), 24)) (off := 8)
      (by decide) rfl _ _).parts (List.forall_mem_singleton.mpr ⟨_, by simp, head⟩)).trans
      ((Changes.framed moved.1 (List.mem_singleton_self _)).parts
        (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, Part.head (by omega)⟩))
  have linked := ((code m1 keep).1 .push).1
  have ex := ((code m1 keep).1 .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have span := (code m1 keep).2
  have stop1 : readLE m1 (vec + 16#64) 8 = out + word (24 * n) := by
    rw [moved.1 _ _ (by simpa using gap.storeField 0 (24 * n) (by omega)),
      field, (gap.storeField (24 * n + 8) 8 (by omega)).read_store, stop]
  obtain ⟨kept1, r15, r14⟩ := held
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, fullFilled, fullInner, fullOuter, put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept1
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept1
  have a16 := field_access access evenVec 16#64 8 (by decide) (by decide)
  have some : (out == 0#64) = false := by simpa using mt null.mpr none
  have at1 : coreRV64StackPushBase + 3222712#64 = spanAt := by decide
  rv_steps 2 linked ex a16 [r8, r9, r20, r21, at1, span, some, stop1, X86.Counts.distance,
    lastCount (Nat.pos_of_ne_zero none) small, tripled n]
  refine ⟨_, .refl, ⟨m1, by simpa only [BitVec.add_assoc] using moved,
    by simpa using ⟨fun _ _ _ => rfl, by simp⟩⟩, ?_⟩
  simp only [none, ↓reduceIte]
  refine ⟨⟨by dsimp only [HeapService.base]; decide, rfl, rfl, by simp [put_apply, r2], ?_⟩, rfl,
    rfl⟩
  have last : word (24 * n) + (array + 24#64) = array + word (24 * (n + 1)) := by
    rw [← next, ← BitVec.add_assoc, BitVec.add_comm (word _), BitVec.add_assoc]
  simp [saved, put_apply, fullFreed, fullFilled, fullInner, fullOuter, *]

end BtcLean.Impl.ISA.RV64.CoreEval
