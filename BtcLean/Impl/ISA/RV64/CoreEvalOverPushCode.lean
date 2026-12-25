import BtcLean.Impl.ISA.RV64.CoreEvalFreePart
import BtcLean.Impl.ISA.RV64.CoreEvalOverSaveCode
import BtcLean.Impl.ISA.RV64.CoreEvalPushLong

/-!
  # The push of OP_OVER on RV64

  Checked claims:
  * `overPushFew`: the code pushes a vector of at most one byte, or any vector
    if the stack is full.
  * `overPushLong`: with room it pushes a vector of more than one byte.
  * `overFree` and `overFreed`: the code releases the vector and goes on with
    the count of the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def pushRaw := isa_region coreRV64EvalScript 11478 94
private def emptyRaw := isa_region coreRV64EvalScript 12796 22
private def fewRaw := isa_region coreRV64EvalScript 13678 20
private def byteRaw := isa_region coreRV64EvalScript 14688 28
private def fullRaw := isa_region coreRV64EvalScript 5918 42

private def pushCode := pushRaw.val
private def emptyCode := emptyRaw.val
private def fewCode := fewRaw.val
private def byteCode := byteRaw.val
private def fullCode := fullRaw.val

private def pushSlice : Slice := ⟨11478, pushCode, by decide +kernel, _, by decide +kernel,
  pushRaw.property⟩
private def emptySlice : Slice := ⟨12796, emptyCode, by decide +kernel, _, by decide +kernel,
  emptyRaw.property⟩
private def fewSlice : Slice := ⟨13678, fewCode, by decide +kernel, _, by decide +kernel,
  fewRaw.property⟩
private def byteSlice : Slice := ⟨14688, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩
private def fullSlice : Slice := ⟨5918, fullCode, by decide +kernel, _, by decide +kernel,
  fullRaw.property⟩

variable {p : Permissions} {E : EvalCall} {out ptr b : Word} {n cap len : Nat} {u : State}
  {r : Nat → Word} {m : Memory}

/-- The release of the vector follows. X11 holds its block. -/
def OverFreeing (E : EvalCall) (ptr : Word) (len : Nat) (t : State) : Prop :=
  Reach E (if len = 0 then 5934 else 5938) [(20, third)] t ∧ t.regs 11 = ptr

/-- The registers over the request. -/
def overHeld (place : Word) (len : Nat) : List (Nat × Word) :=
  [(26, place), (25, word len), (20, third)]

/-- The next header is cleared, and a block is requested. -/
private theorem overEnter (short : len ≤ 520) (site : OverReady E len u)
    (at_ : Appending p E out cap n (E.sp + 672#64) ptr len u.mem)
    (ranges : AppendRoom p E out cap n (E.sp + 672#64)) : CheckedArrives p u fun t =>
      Changes [(placeAt out n, 24)] u.mem t.mem ∧ EvalHold E t.regs ∧
      Regs (overHeld (placeAt out n) len) t.regs ∧
      if len = 0 then t.pc = evalEntry + 11502#64 + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + 11502#64 ∧
        t.regs 10 = word len := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨hold, regs, pcE, zero⟩ := site
  dsimp only at *
  have differ : out + word (24 * cap) ≠ placeAt out n := ranges.some.symm
  rw [at_.last, at_.stop, ite_eq_right differ] at pcE
  simp only [Regs, atEnd, List.cons_append, List.nil_append, List.forall_mem_cons, at_.last]
    at regs
  have access := rowFields ranges.write ranges.even
  have W0 := access.1
  have W1 := access.2.1
  have W2 := access.2.2
  by_cases none : len = 0
  · subst none
    rw [ite_eq_left rfl] at pcE
    subst pcE
    have zero := zero rfl
    refine enterSlice emptySlice emptyCode 0 at_.linked rfl (by decide) fun code ex => ?_
    rv_steps 5 code ex ranges [regs, zero, bne, beq_self_eq_true]
    refine ⟨_, .refl, by rv_moves, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, overHeld, put_apply, regs], ?_⟩
    exact ⟨by dsimp only; decide, rfl⟩
  · rw [ite_eq_right none] at pcE
    subst pcE
    refine enterSlice pushSlice pushCode 0 at_.linked rfl (by decide) fun code ex => ?_
    rv_steps 4 code ex ranges [regs]
    refine ⟨_, .refl, by rv_moves, hold.keep (by simp [evalKept, put_apply]),
      by simp [Regs, overHeld, put_apply, regs], ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨by decide, rfl, rfl⟩

private theorem overTaken : ∀ p, TakenCode p (evalEntry + 11502#64) := by
  copy_taken pushSlice pushCode 24 26

/-- The header names the block. A short vector needs no call. -/
private theorem overHoldFew (few : len ≤ 1)
    (at_ : Appending p E out cap n (E.sp + 672#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 672#64)) (hold : EvalHold E r)
    (regs : Regs (overHeld (placeAt out n) len) r) (block : r 15 = b) :
    CheckedArrives p ⟨evalEntry + 11502#64 + 2#64, r, m⟩ fun t =>
      t.mem = placed m (placeAt out n) b len ∧ EvalHold E t.regs ∧
        t.pc = evalEntry + 13678#64 ∧ Regs [(15, b), (11, ptr), (14, 1#64), (8, word len),
          (26, placeAt out n), (20, third)] t.regs := by
  simp only [Regs, overHeld, List.forall_mem_cons] at regs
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
  have yes : (len ≤ 1) = True := by simpa using few
  have upTo := signedUpTo (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice pushSlice pushCode 26 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 4 code ex room [r2, regs, block, source, sourceEnd, upTo, yes,
    X86.StackReads.beyond away, X86.StackReads.beyondTop away, X86.Counts.distance]
  exact ⟨_, .refl, by rv_norm [placed], hold.keep (by simp [evalKept, put_apply]),
    by dsimp only; decide, by simp [Regs, put_apply, regs, block]⟩

/-- The header names the block, and the copy of a long vector starts. -/
private theorem overHoldLong (many : 1 < len) (short : len ≤ 520)
    (at_ : Appending p E out cap n (E.sp + 672#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 672#64)) (hold : EvalHold E r)
    (regs : Regs (overHeld (placeAt out n) len) r) (block : r 15 = b) :
    CheckedArrives p ⟨evalEntry + 11502#64 + 2#64, r, m⟩ fun t =>
      t.mem = storeLE 8 (placed m (placeAt out n) b len) (E.sp + 120#64) ptr ∧
        EvalHold E t.regs ∧ Regs [(8, word len), (26, placeAt out n), (20, third)] t.regs ∧
        t.pc = (HeapService.move).base ∧ t.regs 1 = evalEntry + 11550#64 ∧ t.regs 10 = b ∧
        t.regs 11 = ptr ∧ t.regs 12 = word len := by
  simp only [Regs, overHeld, List.forall_mem_cons] at regs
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
  have no : (len ≤ 1) = False := by simpa using many
  have upTo := signedUpTo (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice pushSlice pushCode 26 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 6 code ex room [r2, regs, block, source, sourceEnd, upTo, no,
    X86.StackReads.beyond away, X86.StackReads.beyondTop away, X86.Counts.distance]
  exact ⟨_, .refl, by rv_norm [placed], hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, regs], by dsimp only; decide, rfl, by simp [put_apply], rfl,
    rfl⟩

/-- At most one byte is copied, and the element becomes part of the stack. -/
private theorem overByte (few : len ≤ 1) (at_ : Appending p E out cap n (E.sp + 672#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 672#64)) (hold : EvalHold E r)
    (regs : Regs [(15, b), (11, ptr), (14, 1#64), (8, word len), (26, placeAt out n),
      (20, third)] r) (access : len = 1 → SingleByte p E (placeAt out n) (E.sp + 672#64) ptr b) :
    CheckedArrives p ⟨evalEntry + 13678#64, r, m⟩ fun t =>
      t.mem = pushed (copiedOne m b ptr len) E.vec (placeAt out n) b len ∧
        OverFreeing E ptr len t := by
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have fields := rowFields ranges.write ranges.even
  have W1 := fields.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterSlice fewSlice fewCode 0 at_.linked rfl (by decide) fun code ex => ?_
  by_cases one : len = 1
  · subst one
    have access := access rfl
    have from_ := access.1
    have into := access.2.1
    rv_steps 1 code ex ranges [regs, show (word 1 == 1#64) = true by decide]
    refine enterSlice byteSlice byteCode 0 at_.linked rfl (by decide) fun code ex => ?_
    rv_steps 4 code ex ranges [r9, last, regs]
    refine ⟨_, .refl, by rv_norm [pushed, copiedOne, word], ⟨⟨?_,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩, by simp [put_apply, regs]⟩
    · rw [ite_eq_right (by decide)]
      dsimp only
      decide
    · simp [Regs, put_apply, regs]
  · have none : len = 0 := by omega
    subst none
    rv_steps 4 code ex ranges [r9, last, regs, show (word 0 == 1#64) = false by decide]
    refine ⟨_, .refl, by rv_norm [pushed, copiedOne, one, word], ⟨⟨?_,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩, by simp [put_apply, regs]⟩
    · rw [ite_eq_left rfl]
      dsimp only
      decide
    · simp [Regs, put_apply, regs]

/-- After memmove the element becomes part of the stack. -/
private theorem overFinish (some : len ≠ 0)
    (at_ : Appending p E out cap n (E.sp + 672#64) ptr len m)
    (ranges : AppendRoom p E out cap n (E.sp + 672#64))
    (spilled : readLE m (E.sp + 120#64) 8 = ptr) (hold : EvalHold E r)
    (regs : Regs [(8, word len), (26, placeAt out n), (20, third)] r) (block : r 10 = b) :
    CheckedArrives p ⟨evalEntry + 11550#64, r, m⟩ fun t =>
      t.mem = pushed m E.vec (placeAt out n) b len ∧ OverFreeing E ptr len t := by
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have room := ranges.room
  have fields := rowFields ranges.write ranges.even
  have W1 := fields.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  refine enterSlice pushSlice pushCode 72 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, r9, last, regs, block, spilled, X86.StackReads.beyond away]
  refine ⟨_, .refl, by rv_norm [pushed], ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩,
    by simp [put_apply]⟩
  · rw [ite_eq_right some]
    dsimp only
    decide
  · simp [Regs, put_apply, regs]

/-- The call for a full stack. -/
private theorem overFull (site : OverReady E len u)
    (at_ : Appending p E out cap cap (E.sp + 672#64) ptr len u.mem) :
    CheckedArrives p u fun t => Changes (spots E.sp [(120#64, 16)]) u.mem t.mem ∧
      EvalHold E t.regs ∧
      Regs [(20, third)] t.regs ∧ t.pc = growEntry ∧ t.regs 1 = evalEntry + 5930#64 ∧
      t.regs 10 = E.vec ∧ t.regs 11 = placeAt out cap ∧ t.regs 12 = E.sp + 672#64 := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨hold, regs, pcE, -⟩ := site
  dsimp only at *
  have full : out + word (24 * cap) = placeAt out cap := rfl
  rw [at_.last, at_.stop, ite_eq_left full] at pcE
  subst pcE
  simp only [Regs, atEnd, List.cons_append, List.nil_append, List.forall_mem_cons, at_.last]
    at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  refine enterSlice fullSlice fullCode 0 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex at_.linked [r2, r9, regs]
  exact ⟨_, .refl, by rv_spots, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, regs], by dsimp only; decide, rfl, by simp [put_apply],
    by simp [put_apply], by simp [put_apply]⟩

/-- The code after that call. -/
private theorem overAfter (null : len = 0 ↔ ptr = 0)
    (at_ : Appending p E out cap (n + 1) (E.sp + 672#64) ptr len m)
    (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r) (regs : Regs [(20, third)] r) :
    CheckedArrives p ⟨evalEntry + 5930#64, r, m⟩ fun t => t.mem = m ∧ OverFreeing E ptr len t := by
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have source := at_.source
  refine enterSlice fullSlice fullCode 12 at_.linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · rv_steps 1 code ex room [r2, source] 16
    refine ⟨_, .refl, rfl, ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩, by simp [put_apply]⟩
    rw [ite_eq_left none]
    dsimp only
    decide
  · have full : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    rv_steps 1 code ex room [r2, source, full]
    refine ⟨_, .refl, rfl, ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩, by simp [put_apply]⟩
    rw [ite_eq_right none]
    dsimp only
    decide

/-- The push of a vector of at most one byte, or of any vector if the stack is
full. -/
theorem overPushFew (few : len ≤ 1 ∨ n = cap) (short : len ≤ 520) (null : len = 0 ↔ ptr = 0)
    (room : Room p 65776 1744 0 E.sp) (site : OverReady E len u) :
    PushSite p E out cap n (E.sp + 672#64) ptr len u (evalEntry + 11502#64)
      (evalEntry + 11550#64) (evalEntry + 13678#64) (evalEntry + 5930#64) [(120#64, 16)] []
      (overHeld (placeAt out n) len) [] [(20, third)]
      (fun b => [(15, b), (11, ptr), (14, 1#64), (8, word len), (26, placeAt out n), (20, third)])
      (OverFreeing E ptr len) := by
  have less : AppendRoom p E out cap n (E.sp + 672#64) → len ≤ 1 := fun ranges =>
    few.resolve_right fun eq => ranges.some (by rw [eq]; rfl)
  refine ⟨by decide, by simp [saved, overHeld], fun at_ ranges => ?_, overTaken p,
    fun r m b at_ ranges _ hold regs block => ?_, fun few r m b at_ _ ranges hold regs access =>
      overByte few at_ ranges hold regs access,
    fun many r m b at_ ranges _ _ _ => absurd (less ranges) (by omega), fun eq at_ => ?_,
    fun r m out cap at_ hold regs => overAfter null at_ room hold regs⟩
  · obtain ⟨t, path, keep, hold, regs, rest⟩ := overEnter short site at_ ranges
    exact ⟨t, path, keep.mono (by simp), by simp [Cells], hold, regs, rest⟩
  · obtain ⟨t, path, memT, hold, pc, regs⟩ :=
      overHoldFew (less ranges) at_ ranges hold regs block
    refine ⟨t, path, memT, hold, ?_⟩
    rw [ite_eq_left (less ranges)]
    exact ⟨pc, regs⟩
  · subst eq
    exact overFull site at_

/-- The push of a vector of more than one byte into a stack with room. -/
theorem overPushLong (many : 1 < len) (short : len ≤ 520) (site : OverReady E len u) :
    LongPush p E out cap n (E.sp + 672#64) ptr len u (evalEntry + 11502#64)
      (evalEntry + 11550#64) 120#64 (overHeld (placeAt out n) len)
      [(8, word len), (26, placeAt out n), (20, third)] (OverFreeing E ptr len) := by
  refine ⟨by decide, by simp [saved, overHeld], fun at_ ranges => ?_, overTaken p,
    fun r m b at_ ranges hold regs block => overHoldLong many short at_ ranges hold regs block,
    fun r m b at_ ranges spilled hold regs block =>
      overFinish (by omega) at_ ranges spilled hold regs block⟩
  obtain ⟨t, path, keep, hold, regs, rest⟩ := overEnter short site at_ ranges
  rw [ite_eq_right (by omega)] at rest
  exact ⟨t, path, keep, hold, regs, rest⟩

/-- The release of the vector. -/
theorem overFree : FreeEnter OverFreeing 3884 5956 672#64 [(20, third)] := by
  intro p E ptr len u site linked room first stop null
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨⟨pcE, hold⟩, regs⟩, held⟩ := site
  dsimp only at *
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at stop
  by_cases none : len = 0
  · rw [ite_eq_left none] at pcE
    subst pcE
    have zero : r 11 = 0#64 := held.trans (null.mp none)
    refine enterSlice fullSlice fullCode 16 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [zero, beq_self_eq_true]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨⟨by dsimp only; decide, hold.keep (by simp [evalKept])⟩, by simp [Regs, regs]⟩
  · rw [ite_eq_right none] at pcE
    subst pcE
    refine enterSlice fullSlice fullCode 20 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, held, stop, X86.Counts.distance]
    refine ⟨_, .refl, rfl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs],
      by decide, rfl, rfl, rfl⟩

/-- The jump to the count of the elements. -/
theorem overFreed : FreeBack 5956 3884 [(20, third)] := by
  rv_free_back fullSlice fullCode 38

end BtcLean.Impl.ISA.RV64.CoreEval
