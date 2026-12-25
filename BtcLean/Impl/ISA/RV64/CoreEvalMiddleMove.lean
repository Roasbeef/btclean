import BtcLean.Impl.ISA.RV64.CoreEvalInsertCode
import BtcLean.Impl.ISA.RV64.CoreEvalMiddleItem
import BtcLean.Impl.ISA.RV64.CoreEvalMoveLoop

/-!
  # Moving the old headers around a new one on RV64

  The headers below the place move to the start of the new block, and the
  headers above it move behind the new header. The old block then goes back
  to the allocator.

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
  {sp vec out item cell array place a : Word} {i n len : Nat}

/-- One round of the first loop. -/
private theorem firstRound (ex : TextAccess p growEntry coreRV64StackCopy.size) :
    MoveRound p growEntry coreRV64StackCopy 210 230 (g 22) g := by
  intro m r src dest linked held read evenSrc write evenDest
  obtain ⟨kept, r15, r14⟩ := held
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at kept
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  obtain ⟨s0, s8, s16⟩ := rowFields read evenSrc
  obtain ⟨w0, w8, w16⟩ := rowFields write evenDest
  rv_steps 4 linked ex w0 [r15, r14, r22]
  rv_round_done src (g 22) [r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27]

/-- One round of the second loop. -/
private theorem secondRound (ex : TextAccess p growEntry coreRV64StackCopy.size) :
    MoveRound p growEntry coreRV64StackCopy 278 298 (g 8) g := by
  intro m r src dest linked held read evenSrc write evenDest
  obtain ⟨kept, r15, r14⟩ := held
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at kept
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  obtain ⟨s0, s8, s16⟩ := rowFields read evenSrc
  obtain ⟨w0, w8, w16⟩ := rowFields write evenDest
  rv_steps 4 linked ex w0 [r15, r14, r8]
  rv_round_done src (g 8) [r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27]

/-- The registers between the loops. -/
def middleStored (g : Nat → Word) (out vec cell item : Word) (i n len : Nat) (array a : Word) :
    Nat → Word :=
  put (middleFilled g out vec cell item i n len array a) 24 (a + word len)

/-- The registers during the release. -/
def middleFreed (g : Nat → Word) (out vec cell item : Word) (i n len : Nat) (array a : Word) :
    Nat → Word :=
  put (middleStored g out vec cell item i n len array a) 23 (array + word (24 * (n + 1)))

/-- The first loop, if there are headers below the place. -/
private theorem middleBelow (linked : Linked p m) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = middleFilled g out vec cell item i n len array a j)
    (small : i ≤ 1024) (evenArray : array.toNat % 8 = 0) (evenOut : out.toNat % 8 = 0)
    (write : DataAccess p.writable (array + word (24 * i) + 8#64) 8)
    (fill : Span p.writable array (24 * i)) (read : Span p.readable out (24 * i))
    (apart : DisjointRead array (24 * i) out (24 * i))
    (spanRead : DataAccess p.readable spanAt 8)
    (span : ∀ heap, Changes [(array, 24 * i)]
      (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) heap →
      readLE heap spanAt 8 = spanThird) :
    CheckedArrives p ⟨growEntry + 196, r, m⟩ (fun t => t.pc = growEntry + 268 ∧
      (∀ j ∈ 2 :: saved, t.regs j = put (middleStored g out vec cell item i n len array a) 2 sp j) ∧
      Relocated (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) t.mem out array i) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  rw [saved_all] at kept
  simp only [middleFilled, middleInner, middleOuter, put_apply, Nat.reduceEqDiff,
    ↓reduceIte] at kept
  obtain ⟨r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  by_cases none : i = 0
  · subst none
    have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
    rw [zero] at write r22 r23 ⊢
    rv_steps 3 linked ex write [r18, r20, r22, r23, r24, r25, beq_self_eq_true] 268
    refine ⟨_, .refl, rfl, ?_, ⟨fun _ _ _ => rfl, by simp⟩⟩
    simp [saved, put_apply, middleStored, middleFilled, middleInner, middleOuter, *]
  have w8 := write
  rw [BitVec.add_assoc] at w8
  have ends := X86.Counts.differ out (n := 24 * i) (by omega) (by omega)
  have ends' : (out == out + word (24 * i)) = false := by rwa [Bool.beq_comm]
  refine CheckedArrives.andThen (mid := fun t => t.pc = growEntry + 210 ∧
    Cursors (put (middleStored g out vec cell item i n len array a) 2 sp) out array t.regs ∧
    t.mem = storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) ?_ ?_
  · rv_steps 3 linked ex w8 [r18, r20, r22, r23, r24, r25, ends'] 210
    refine ⟨_, .refl, rfl, ⟨?_, by simp [put_apply], by simp [put_apply]⟩, rfl⟩
    simp [saved, put_apply, middleStored, middleFilled, middleInner, middleOuter, *]
  rintro ⟨pc1, r1, m1⟩ path1 ⟨pcE, held, mem1⟩
  dsimp only at pcE held mem1
  subst pcE
  have linked1 := path1.mapped linked ex.2
  have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
  refine CheckedArrives.andThen (moveAll (m := m1) (heap := m1) (regs := r1) (i := 0)
    (firstRound (g := put (middleStored g out vec cell item i n len array a) 2 sp) ex) linked1 ex
    read evenOut fill evenArray apart small (by omega)
    (by simp [put_apply, middleStored, middleFilled, middleInner, middleOuter])
    ⟨fun _ _ _ => rfl, by simp⟩ (by rw [zero, zero]; exact held)) ?_
  rintro ⟨pc2, r2, m2⟩ path2 ⟨pcE, held2, moved⟩
  dsimp only at pcE held2 moved
  subst pcE
  have linked2 := path2.mapped linked1 ex.2
  subst mem1
  have at_ := span m2 (.framed moved.1 (List.mem_singleton_self _))
  obtain ⟨kept2, r15, r14⟩ := held2
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, middleStored, middleFilled, middleInner, middleOuter, put_apply, Nat.reduceEqDiff,
    ↓reduceIte] at kept2
  obtain ⟨s2, s3, s4, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := kept2
  have at1 : coreRV64StackCopyBase + 3107794#64 = spanAt := by decide
  rv_steps 1 linked2 ex spanRead [s18, s20, s22, at1, at_, lastCount (Nat.pos_of_ne_zero none)
    small, tripled i] 268
  refine ⟨_, .refl, rfl, ?_, by simpa only [BitVec.add_assoc] using moved⟩
  simp [saved, put_apply, middleStored, middleFilled, middleInner, middleOuter,
    BitVec.add_comm (word (24 * i)) array, *]

/-- The number of headers above the place. -/
private theorem sizeCount (some : 0 < n) (small : n ≤ 1024) :
    ((((word (24 * n) + 18446744073709551592#64) >>> 3 * spanThird) <<< 3) >>> 3 + 1#64) =
      word n := by
  have := lastCount (out := 0#64) some small
  rwa [BitVec.neg_zero, BitVec.add_zero, BitVec.zero_add] at this

/-- The same as part of a sum. -/
private theorem sizeSum (some : 0 < n) (small : n ≤ 1024) (x : Word) :
    (((word (24 * n) + 18446744073709551592#64) >>> 3 * spanThird) <<< 3) >>> 3 + (1#64 + x) =
      word n + x := by
  rw [← BitVec.add_assoc, sizeCount some small]

/-- The size of these headers. -/
private theorem tripledSum (k : Nat) : (word k + word k <<< 1) <<< 3 = word (24 * k) := by
  rw [BitVec.add_comm, tripled]

/-- The second loop, if there are headers above the place. -/
private theorem middleAbove (linked : Linked p m) (le : i ≤ n)
    (kept : ∀ j ∈ 2 :: saved,
      r j = put (middleStored g out vec cell item i n len array a) 2 sp j)
    (small : n ≤ 1024) (evenArray : array.toNat % 8 = 0) (evenOut : out.toNat % 8 = 0)
    (fill : Span p.writable (array + word (24 * (i + 1))) (24 * (n - i)))
    (read : Span p.readable (out + word (24 * i)) (24 * (n - i)))
    (apart : DisjointRead (array + word (24 * (i + 1))) (24 * (n - i)) (out + word (24 * i))
      (24 * (n - i)))
    (spanRead : DataAccess p.readable spanAt 8)
    (span : ∀ heap, Changes [(array + word (24 * (i + 1)), 24 * (n - i))] m heap →
      readLE heap spanAt 8 = spanThird) :
    CheckedArrives p ⟨growEntry + 268, r, m⟩ (fun t => t.pc = growEntry + 334 ∧
      (∀ j ∈ 2 :: saved, t.regs j = put (middleFreed g out vec cell item i n len array a) 2 sp j) ∧
      Relocated m t.mem (out + word (24 * i)) (array + word (24 * (i + 1))) (n - i)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, middleStored, middleFilled, middleInner, middleOuter, put_apply, Nat.reduceEqDiff,
    ↓reduceIte] at kept
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  have next : array + (word (24 * i) + 24#64) = array + word (24 * (i + 1)) := by
    rw [← BitVec.add_assoc]
    exact Relocated.advanceSlot array i
  by_cases last : i = n
  · subst last
    rv_steps 1 linked ex spanRead [r8, r22, r23, next, beq_self_eq_true] 334
    refine ⟨_, .refl, rfl, ?_, ⟨fun _ _ _ => rfl, by simp⟩⟩
    simp [saved, put_apply, middleFreed, middleStored, middleFilled, middleInner, middleOuter, *]
  have stop : out + word (24 * n) = out + word (24 * i) + word (24 * (n - i)) := by
    rw [BitVec.add_assoc, X86.Counts.add]
    congr 2
    omega
  have differ : (out + word (24 * n) == out + word (24 * i)) = false := by
    simpa using mt (Relocated.sameSlot out le small).mp last ∘ Eq.symm
  refine CheckedArrives.andThen (mid := fun t => t.pc = growEntry + 278 ∧
    Cursors (put (put (middleStored g out vec cell item i n len array a) 23
      (array + word (24 * (i + 1)))) 2 sp) (out + word (24 * i)) (array + word (24 * (i + 1)))
      t.regs ∧ t.mem = m) ?_ ?_
  · rv_steps 2 linked ex spanRead [r8, r22, r23, next, differ] 278
    refine ⟨_, .refl, rfl, ⟨?_, by simp [put_apply], by simp [put_apply]⟩, rfl⟩
    simp [saved, put_apply, middleStored, middleFilled, middleInner, middleOuter, *]
  rintro ⟨pc1, r1, m1⟩ path1 ⟨pcE, held, mem1⟩
  dsimp only at pcE held mem1
  subst pcE
  have linked1 := path1.mapped linked ex.2
  have zero (x : Word) : x + word (24 * 0) = x := BitVec.add_zero x
  refine CheckedArrives.andThen (moveAll (m := m1) (heap := m1) (regs := r1) (i := 0)
    (secondRound (g := put (put (middleStored g out vec cell item i n len array a) 23
      (array + word (24 * (i + 1)))) 2 sp) ex) linked1 ex read (header_even evenOut i) fill
    (header_even evenArray _) apart (by omega) (by omega)
    (by simp [put_apply, middleStored, middleFilled, middleInner, middleOuter, stop])
    ⟨fun _ _ _ => rfl, by simp⟩ (by rw [zero, zero]; exact held)) ?_
  rintro ⟨pc2, r2, m2⟩ path2 ⟨pcE, held2, moved⟩
  dsimp only at pcE held2 moved
  subst pcE
  have linked2 := path2.mapped linked1 ex.2
  subst mem1
  have at_ := span m2 (.framed moved.1 (List.mem_singleton_self _))
  obtain ⟨kept2, r15, r14⟩ := held2
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, middleStored, middleFilled, middleInner, middleOuter, put_apply, Nat.reduceEqDiff,
    ↓reduceIte] at kept2
  obtain ⟨s2, s3, s4, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := kept2
  have s8' := s8.trans stop
  have at1 : coreRV64StackCopyBase + 3107794#64 = spanAt := by decide
  have ends : array + (word (24 * (i + 1)) + word (24 * (n - i))) =
      array + word (24 * (n + 1)) := by
    rw [X86.Counts.add]
    congr 2
    omega
  have rest : out + (word (24 * i) + (word (24 * (n - i)) + -(out + word (24 * i)))) =
      word (24 * (n - i)) := by
    rw [← BitVec.add_assoc, X86.Counts.distance]
  rv_steps 1 linked2 ex spanRead [s8', s22, s23, at1, at_, rest, sizeCount (n := n - i)
    (by omega) (by omega), sizeSum (n := n - i) (by omega) (by omega), tripledSum (n - i), ends] 334
  refine ⟨_, .refl, rfl, ?_, moved⟩
  simp [saved, put_apply, middleFreed, middleStored, middleFilled, middleInner, middleOuter, *]

/-- After the loops the old block is released. -/
private theorem middleRelease (linked : Linked p m)
    (kept : ∀ j ∈ 2 :: saved, r j = put (middleFreed g out vec cell item i n len array a) 2 sp j)
    (null : n = 0 ↔ out = 0) (access : Span p.readable vec 24) (evenVec : vec.toNat % 8 = 0)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 334, r, m⟩ (fun t => t.mem = m ∧
      if n = 0 then CallSite sp (middleFreed g out vec cell item i n len array a)
        (growEntry + 356) t
      else Calling sp (middleFreed g out vec cell item i n len array a) t.mem
        (HeapService.delete).base (growEntry + 356) t ∧ t.regs 10 = out ∧
        t.regs 11 = word (24 * n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have a16 := field_access access evenVec 16#64 8 (by decide) (by decide)
  have same (j : Nat) (mem : j ∈ 2 :: saved) := kept j mem
  simp only [saved, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, middleFreed, middleStored, middleFilled, middleInner, middleOuter, put_apply,
    Nat.reduceEqDiff, ↓reduceIte] at kept
  obtain ⟨r2, r3, r4, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27⟩ := kept
  by_cases none : n = 0
  · have zero : (out == 0#64) = true := by simpa using null.mp none
    simp only [none, ↓reduceIte]
    rv_steps 1 linked ex a16 [r18, zero] 356
    refine ⟨_, .refl, rfl, rfl, r2, fun j own => ?_⟩
    subst none
    have other : j ≠ 2 := by
      rintro rfl
      simp [saved] at own
    refine (same j (List.mem_cons_of_mem _ own)).trans ?_
    simp only [put_apply, other, ↓reduceIte, ite_self]
  · have some : (out == 0#64) = false := by simpa using mt null.mpr none
    simp only [none, ↓reduceIte]
    rv_steps 2 linked ex a16 [r18, r19, some, stop, X86.Counts.distance]
    refine ⟨_, .refl, rfl, ⟨by dsimp only [HeapService.base]; decide, rfl, rfl,
      by simp [put_apply, r2], ?_⟩, rfl, rfl⟩
    simp [saved, put_apply, middleFreed, middleStored, middleFilled, middleInner, middleOuter, *]

/-- From the new element to the state without the old block. -/
theorem middleMove (code : ∀ heap, Changes [(array, 24 * (n + 1))] m heap →
      Linked p heap ∧ readLE heap spanAt 8 = spanThird)
    (spanRead : DataAccess p.readable spanAt 8) (top : r 2 = sp)
    (kept : ∀ j ∈ saved, r j = middleFilled g out vec cell item i n len array a j) (le : i ≤ n)
    (small : n ≤ 1024) (evenArray : array.toNat % 8 = 0) (evenOut : out.toNat % 8 = 0)
    (evenVec : vec.toNat % 8 = 0)
    (fill : Span p.writable array (24 * (n + 1))) (read : Span p.readable out (24 * n))
    (apart : DisjointRead array (24 * (n + 1)) out (24 * n)) (null : n = 0 ↔ out = 0)
    (access : Span p.readable vec 24) (gap : DisjointRead array (24 * (n + 1)) (vec + 16#64) 8)
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) :
    CheckedArrives p ⟨growEntry + 196, r, m⟩ (fun t =>
      Parted (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) t.mem out array i n ∧
      if n = 0 then CallSite sp (middleFreed g out vec cell item i n len array a)
        (growEntry + 356) t
      else Calling sp (middleFreed g out vec cell item i n len array a) t.mem
        (HeapService.delete).base (growEntry + 356) t ∧ t.regs 10 = out ∧
        t.regs 11 = word (24 * n)) := by
  have field : array + word (24 * i) + 8#64 = array + BitVec.ofNat 64 (24 * i + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have inside (j k : Nat) (fit : 24 * j + k ≤ 24 * (n + 1)) :
      Part (array + word (24 * j), k) (array, 24 * (n + 1)) := by
    refine Part.at_ (s := (array, 24 * (n + 1))) (word (24 * j)) k ?_
    rw [X86.Counts.value (by omega)]
    exact fit
  have place : Span p.writable (array + word (24 * i)) 24 := fill.field (24 * i) 24 (by omega)
  have write := field_access place (header_even evenArray i) 8#64 8 (by decide) (by decide)
  have store : Changes [(array, 24 * (n + 1))] m
      (storeLE 8 m (array + word (24 * i) + 8#64) (a + word len)) :=
    (Changes.store (List.mem_singleton_self (array + word (24 * i), 24)) (off := 8)
      (by decide) rfl _ _).parts (List.forall_mem_singleton.mpr
        ⟨_, by simp, inside i 24 (by omega)⟩)
  have low {heap heap' : Memory} (keep : Changes [(array, 24 * i)] heap heap') :
      Changes [(array, 24 * (n + 1))] heap heap' :=
    keep.parts (List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _,
      Part.head (by omega)⟩)
  have high {heap heap' : Memory}
      (keep : Changes [(array + word (24 * (i + 1)), 24 * (n - i))] heap heap') :
      Changes [(array, 24 * (n + 1))] heap heap' :=
    keep.parts (List.forall_mem_singleton.mpr ⟨_, by simp, inside (i + 1) _ (by omega)⟩)
  refine CheckedArrives.andThen (middleBelow (code m .refl).1 top kept (by omega) evenArray evenOut
    write (by simpa using fill.field 0 (24 * i) (by omega))
    (by simpa using read.field 0 (24 * i) (by omega))
    (by simpa using (apart.storeField 0 (24 * i) (by omega)).field 0 (24 * i) (by omega)) spanRead
    fun heap keep => (code heap (store.trans (low keep))).2) ?_
  rintro ⟨pc1, r1, m1⟩ path1 ⟨pcE, kept1, first⟩
  dsimp only at pcE kept1 first
  subst pcE
  have keep1 := store.trans (low (.framed first.1 (List.mem_singleton_self _)))
  refine CheckedArrives.andThen (middleAbove (code m1 keep1).1 le kept1 small evenArray evenOut
    (fill.field (24 * (i + 1)) (24 * (n - i)) (by omega))
    (read.field (24 * i) (24 * (n - i)) (by omega))
    ((apart.storeField (24 * (i + 1)) (24 * (n - i)) (by omega)).field (24 * i) (24 * (n - i))
      (by omega)) spanRead fun heap keep => (code heap (keep1.trans (high keep))).2) ?_
  rintro ⟨pc2, r2, m2⟩ path2 ⟨pcE, kept2, second⟩
  dsimp only at pcE kept2 second
  subst pcE
  have keep2 := keep1.trans (high (.framed second.1 (List.mem_singleton_self _)))
  have stop2 : readLE m2 (vec + 16#64) 8 = out + word (24 * n) := by
    rw [second.1 _ _ (gap.storeField (24 * (i + 1)) (24 * (n - i)) (by omega)),
      first.1 _ _ (by simpa using gap.storeField 0 (24 * i) (by omega)),
      field, (gap.storeField (24 * i + 8) 8 (by omega)).read_store, stop]
  obtain ⟨t, path3, mem, done⟩ := middleRelease (code m2 keep2).1 kept2 null access evenVec stop2
  exact ⟨t, path3, mem ▸ ⟨m1, first, second⟩, done⟩

end BtcLean.Impl.ISA.RV64.CoreEval
