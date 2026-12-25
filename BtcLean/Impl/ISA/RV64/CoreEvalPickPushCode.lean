import BtcLean.Impl.ISA.RV64.CoreEvalFreePart

/-!
  # The push of OP_PICK and OP_ROLL on RV64

  Checked claims:
  * `pickPush`: the code pushes the copy in the frame.
  * `pickFree` and `pickFreed`: it releases the copy and goes on with the count
    of the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def bodyRaw := isa_region coreRV64EvalScript 8742 150
private def stubRaw := isa_region coreRV64EvalScript 11612 34
private def smallRaw := isa_region coreRV64EvalScript 13592 28
private def byteRaw := isa_region coreRV64EvalScript 14654 28

private def bodyCode := bodyRaw.val
private def stubCode := stubRaw.val
private def smallCode := smallRaw.val
private def byteCode := byteRaw.val

private def bodySlice : Slice := ⟨8742, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def stubSlice : Slice := ⟨11612, stubCode, by decide +kernel, _, by decide +kernel,
  stubRaw.property⟩
private def smallSlice : Slice := ⟨13592, smallCode, by decide +kernel, _, by decide +kernel,
  smallRaw.property⟩
private def byteSlice : Slice := ⟨14654, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩

variable {p : Permissions} {E : EvalCall} {out ptr b : Word} {n cap len : Nat} {u : State}
  {r : Nat → Word} {m : Memory}

/-- The release of the copy follows. X8 holds its block. -/
def PickFreeing (E : EvalCall) (ptr : Word) (len : Nat) (t : State) : Prop :=
  Reach E (if len = 0 then 3884 else 8864) [(20, third)] t ∧ (len ≠ 0 → t.regs 8 = ptr)

/-- The registers over the request. X25 has the address of the next header. -/
abbrev pickHeld (place : Word) (len : Nat) : List (Nat × Word) :=
  [(25, place), (26, word len), (20, third)]

/-- The next header is cleared, and a block is requested. -/
private theorem pushEnter (short : len ≤ 520)
    (site : Reach E 8742 [(25, readLE u.mem (E.vec + 8#64) 8), (20, third)] u)
    (at_ : Appending p E out cap n (E.sp + 696#64) ptr len u.mem)
    (ranges : AppendRoom p E out cap n (E.sp + 696#64)) : CheckedArrives p u fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp []) u.mem t.mem ∧ EvalHold E t.regs ∧
      Regs (pickHeld (placeAt out n) len) t.regs ∧
      if len = 0 then t.pc = evalEntry + 8796#64 + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 8796#64 ∧
        t.regs 10 = word len := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  have last := at_.last
  have stop := at_.stop
  simp only [Regs, List.forall_mem_cons, last] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := ranges.room
  have linked := at_.linked
  have source := at_.source
  have sourceEnd := at_.sourceEnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at sourceEnd
  have differ : (placeAt out n == out + word (24 * cap)) = false := by simpa using ranges.some
  have access := rowFields ranges.write ranges.even
  have W0 := access.1
  have W1 := access.2.1
  have W2 := access.2.2
  have v16 := field_access ranges.vecRead ranges.vecEven 16#64 8 (by decide) (by decide)
  refine enterSlice bodySlice bodyCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have same : (ptr + word len == ptr) = true := by simp [none, word]
    rv_steps 5 code ex room [r2, r9, stop, regs, differ, source, sourceEnd, same,
      X86.Counts.distance]
    refine enterSlice stubSlice stubCode 0 (by still_linked linked room) rfl (by decide)
      fun code ex => ?_
    rv_steps 1 code ex room []
    refine ⟨_, .refl, by rv_moves, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, regs], ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl⟩
  · have same : (ptr + word len == ptr) = false := X86.Counts.differ ptr (by omega) (by omega)
    have plus := signedNonneg (n := len) (by omega)
    rv_steps 7 code ex room [r2, r9, stop, regs, differ, source, sourceEnd, same, plus,
      X86.Counts.distance]
    refine ⟨_, .refl, by rv_moves, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, put_apply, regs], ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨by decide, rfl, rfl⟩

private theorem pushTaken : ∀ p, TakenCode p (evalEntry + 8796#64) := by
  copy_taken bodySlice bodyCode 54 56

/-- The header names the block, and the size decides about the copy. -/
private theorem pushHold (short : len ≤ 520)
    (at_ : Appending p E out cap n (E.sp + 696#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 696#64)) (hold : EvalHold E r)
    (regs : Regs (pickHeld (placeAt out n) len) r) (block : r 15 = b) :
    CheckedArrives p ⟨evalEntry + 8796#64 + 2#64, r, m⟩ fun t =>
      t.mem = placed m (placeAt out n) b len ∧ EvalHold E t.regs ∧
      if len ≤ 1 then t.pc = evalEntry + 13592#64 ∧
        Regs ((15, b) :: (8, ptr) :: (14, 1#64) :: pickHeld (placeAt out n) len) t.regs
      else Regs ((8, ptr) :: pickHeld (placeAt out n) len) t.regs ∧
        t.pc = (HeapService.move).base ∧ t.regs 1 = evalEntry + 8848#64 ∧ t.regs 10 = b ∧
        t.regs 11 = ptr ∧ t.regs 12 = word len := by
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := ranges.room
  have source := at_.source
  have sourceEnd := at_.sourceEnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at sourceEnd
  have access := rowFields ranges.write ranges.even
  have W0 := access.1
  have W1 := access.2.1
  have W2 := access.2.2
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have over := signedOver (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice bodySlice bodyCode 56 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, regs, block, source, sourceEnd,
    X86.StackReads.beyond away, X86.StackReads.beyondTop away, X86.Counts.distance,
    BitVec.add_comm (word len) b]
  by_cases few : len ≤ 1
  · have no : (1 < len) = False := by simpa using few
    rv_steps 2 code ex room [over, no, r2, sourceEnd, X86.StackReads.beyond away,
      X86.StackReads.beyondTop away, X86.Counts.distance]
    refine ⟨_, .refl, by rv_norm [placed], hold.keep (by simp [evalKept, put_apply]), ?_⟩
    dsimp only
    rw [ite_eq_left few]
    exact ⟨by decide, by simp [Regs, put_apply, regs, block]⟩
  · have yes : (1 < len) = True := by simpa using few
    rv_steps 2 code ex room [over, yes, r2, sourceEnd, X86.StackReads.beyond away,
      X86.StackReads.beyondTop away, X86.Counts.distance]
    refine ⟨_, .refl, by rv_norm [placed], hold.keep (by simp [evalKept, put_apply]), ?_⟩
    dsimp only
    rw [ite_eq_right few]
    exact ⟨by simp [Regs, put_apply, regs], by decide, rfl, by simp [put_apply, block], rfl, rfl⟩

/-- At most one byte is copied, and the element becomes part of the stack. -/
private theorem pushByte (few : len ≤ 1) (null : len = 0 ↔ ptr = 0)
    (at_ : Appending p E out cap n (E.sp + 696#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 696#64)) (hold : EvalHold E r)
    (regs : Regs ((15, b) :: (8, ptr) :: (14, 1#64) :: pickHeld (placeAt out n) len) r)
    (access : len = 1 → SingleByte p E (placeAt out n) (E.sp + 696#64) ptr b) :
    CheckedArrives p ⟨evalEntry + 13592#64, r, m⟩ fun t =>
      t.mem = pushed (copiedOne m b ptr len) E.vec (placeAt out n) b len ∧
        PickFreeing E ptr len t := by
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have linked := at_.linked
  have fields := rowFields ranges.write ranges.even
  have W1 := fields.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterSlice smallSlice smallCode 0 linked rfl (by decide) fun code ex => ?_
  by_cases one : len = 1
  · subst one
    have access := access rfl
    have from_ := access.1
    have into := access.2.1
    rv_steps 1 code ex ranges [regs, show (word 1 == 1#64) = true by decide]
    refine enterSlice byteSlice byteCode 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 3 code ex ranges [r9, last, regs]
    refine enterSlice bodySlice bodyCode 120 (by still_linked linked ranges) rfl (by decide)
      fun code ex => ?_
    rv_steps 1 code ex ranges [r9] 122
    refine ⟨_, .refl, by rv_norm [pushed, copiedOne, word], ⟨⟨?_,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩, fun _ => by simp [put_apply, regs]⟩
    · rw [ite_eq_right (by decide)]
      dsimp only
      decide
    · simp [Regs, put_apply, regs]
  · have none : len = 0 := by omega
    subst none
    have zero : ptr = 0#64 := null.mp rfl
    subst zero
    rv_steps 5 code ex ranges [r9, last, regs, show (word 0 == 1#64) = false by decide, bne,
      beq_self_eq_true]
    refine ⟨_, .refl, by rv_norm [pushed, copiedOne, one, word], ⟨⟨?_,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩, fun some => absurd rfl some⟩
    · rw [ite_eq_left rfl]
      dsimp only
      decide
    · simp [Regs, put_apply, regs]

/-- After memmove the element becomes part of the stack. -/
private theorem pushFinish (some : len ≠ 0)
    (at_ : Appending p E out cap n (E.sp + 696#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 696#64)) (hold : EvalHold E r)
    (regs : Regs ((8, ptr) :: pickHeld (placeAt out n) len) r) (block : r 10 = b) :
    CheckedArrives p ⟨evalEntry + 8848#64, r, m⟩ fun t =>
      t.mem = pushed m E.vec (placeAt out n) b len ∧ PickFreeing E ptr len t := by
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have fields := rowFields ranges.write ranges.even
  have W1 := fields.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterSlice bodySlice bodyCode 106 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex ranges [r9, last, regs, block] 122
  refine ⟨_, .refl, by rv_norm [pushed], ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩,
    fun _ => by simp [put_apply, regs]⟩
  · rw [ite_eq_right some]
    dsimp only
    decide
  · simp [Regs, put_apply, regs]

/-- The call for a full stack. -/
private theorem pushFull
    (site : Reach E 8742 [(25, readLE u.mem (E.vec + 8#64) 8), (20, third)] u)
    (at_ : Appending p E out cap cap (E.sp + 696#64) ptr len u.mem)
    (readVec : Span p.readable E.vec 24) (evenVec : E.vec.toNat % 8 = 0) :
    CheckedArrives p u fun t => Changes (spots E.sp []) u.mem t.mem ∧ EvalHold E t.regs ∧
      Regs [(20, third)] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 11630#64 ∧
      t.regs 10 = E.vec ∧ t.regs 11 = placeAt out cap ∧ t.regs 12 = E.sp + 696#64 := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  have last := at_.last
  have stop : readLE m (E.vec + 16#64) 8 = placeAt out cap := at_.stop
  simp only [Regs, List.forall_mem_cons, last] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have v16 := field_access readVec evenVec 16#64 8 (by decide) (by decide)
  refine enterSlice bodySlice bodyCode 0 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex at_.linked [r9, stop, regs, beq_self_eq_true]
  refine enterSlice stubSlice stubCode 6 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex at_.linked [r2, r9, regs]
  exact ⟨_, .refl, .refl, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, regs], by dsimp only; decide, rfl, by simp [put_apply],
    by simp [put_apply], by simp [put_apply]⟩

/-- The code after that call. -/
private theorem pushAfter (null : len = 0 ↔ ptr = 0)
    (at_ : Appending p E out cap (n + 1) (E.sp + 696#64) ptr len m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r) (regs : Regs [(20, third)] r) :
    CheckedArrives p ⟨evalEntry + 11630#64, r, m⟩ fun t => t.mem = m ∧ PickFreeing E ptr len t := by
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have source := at_.source
  refine enterSlice stubSlice stubCode 18 at_.linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have zero : ptr = 0#64 := null.mp none
    subst zero
    rv_steps 2 code ex room [r2, source, bne, beq_self_eq_true]
    refine ⟨_, .refl, rfl, ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩, fun some => absurd none some⟩
    rw [ite_eq_left none]
    dsimp only
    decide
  · have full : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    rv_steps 2 code ex room [r2, source, bne, full]
    refine ⟨_, .refl, rfl, ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩, fun _ => by simp [put_apply]⟩
    rw [ite_eq_right none]
    dsimp only
    decide

/-- The push of the copy. -/
theorem pickPush (short : len ≤ 520) (null : len = 0 ↔ ptr = 0)
    (room : Room p 65776 1744 0 E.sp) (readVec : Span p.readable E.vec 24)
    (evenVec : E.vec.toNat % 8 = 0)
    (site : Reach E 8742 [(25, readLE u.mem (E.vec + 8#64) 8), (20, third)] u) :
    PushSite p E out cap n (E.sp + 696#64) ptr len u (evalEntry + 8796#64) (evalEntry + 8848#64)
      (evalEntry + 13592#64) (evalEntry + 11630#64) [] [] (pickHeld (placeAt out n) len)
      ((8, ptr) :: pickHeld (placeAt out n) len) [(20, third)]
      (fun b => (15, b) :: (8, ptr) :: (14, 1#64) :: pickHeld (placeAt out n) len)
      (PickFreeing E ptr len) := by
  refine ⟨by decide, by simp [saved], fun at_ ranges => ?_, pushTaken p,
    fun r m b at_ ranges _ hold regs block => pushHold short at_ ranges hold regs block,
    fun few r m b at_ _ ranges hold regs access =>
      pushByte few null at_ ranges hold regs access,
    fun many r m b at_ ranges hold regs block =>
      pushFinish (by omega) at_ ranges hold regs block,
    fun eq at_ => ?_, fun r m out cap at_ hold regs => pushAfter null at_ room hold regs⟩
  · obtain ⟨t, path, keep, hold, regs, rest⟩ := pushEnter short site at_ ranges
    exact ⟨t, path, keep, by simp [Cells], hold, regs, rest⟩
  · subst eq
    exact pushFull site at_ readVec evenVec

/-- The release of the copy. -/
theorem pickFree : FreeEnter PickFreeing 3884 8880 696#64 [(20, third)] := by
  free_held bodySlice bodyCode 122

/-- The jump to the count of the elements. -/
theorem pickFreed : FreeBack 8880 3884 [(20, third)] := by
  rv_free_back bodySlice bodyCode 138

end BtcLean.Impl.ISA.RV64.CoreEval
