import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.InterpreterMultiSigsCode

/-!
  # The removal of the operands on x86-64

  After the walk a loop removes the two counts, the keys and the signatures.
  The rule against nonempty signatures of a failed check is policy, so its
  flag is clear here. While the loop runs, the slot of the stack pointer
  holds that flag, and R13 holds the pointer.

  Checked claims:
  * The steps before the loop, of one iteration and after the loop.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out last head a : Word} {r : Nat → Word}
  {f : Flags} {c n : Nat} {flags : Script.Flags}

/-- Without signatures there is no walk. -/
theorem cleanEnter {total : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (totalAt : readLE m (sp + 40#64) 4 = word total)
    (small : total < 64) (some : 0 < total) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last) :
    CheckedArrives p ⟨evalEntry + 16300, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16325 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 15 = word (total - 1) ∧
      t.regs 0 = out ∧ t.regs 6 = last ∧ ∀ j ∈ [4, 5, 12, 13, 14], t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16300 = Part.clean.base + 0 by decide]
  have r8' : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0' : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  x86_steps 1 linked ex room [frame, totalAt, vecAt, first, end_,
    Counts.low (show total < 2 ^ 32 by omega), lessOne some (show total < 2 ^ 32 by omega)] 25
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl, rfl,
    by simp [put_apply]⟩

/-- The first byte of a stored word. -/
private theorem firstByte (m : Memory) (b v : Word) :
    (readLE (storeLE 4 m b v) b 1).truncate 8 = v.truncate 8 := by
  rw [Btcd.RiscV.readByte]
  simp [storeLE]

/-- The slots that the loop uses for other values. -/
def cleanSlots : List (Word × Nat) := [(56#64, 8), (160#64, 4)]

/-- The loop gets its registers. The script pointer waits in the frame. -/
theorem cleanSetup {keys : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (flagsAt : readLE m (sp + 104#64) 4 = Eval.Consensus.argument flags)
    (keysAt : readLE m (sp + 28#64) 4 = word keys) (small : keys < 64) :
    CheckedArrives p ⟨evalEntry + 16325, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16391 ∧ t.fsBase = fs ∧ Changes (spots sp cleanSlots) m t.mem ∧
      readLE t.mem (sp + 56#64) 8 = r 12 ∧ (readLE t.mem (sp + 160#64) 1).truncate 8 &&& 1#8 = 0#8 ∧
      t.regs 13 = vec ∧ (t.regs 12).truncate 32 = (r 13).truncate 32 ∧ t.regs 3 = word keys ∧
      ∀ j ∈ [0, 4, 5, 6, 14, 15], t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16325 = Part.clean.base + 25 by decide]
  x86_steps 3 linked ex room [frame, vecAt, flagsAt, keysAt,
    Counts.low (show keys < 2 ^ 32 by omega)] 91
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, ?_, ?_, ?_, rfl, ?_, rfl,
    by simp [put_apply]⟩
  · unfold cleanSlots; spot_changes
  · x86_norm [frame]
  · dsimp only
    rw [firstByte]
    have policy := (Eval.Consensus.masks flags).2.1
    generalize Eval.Consensus.argument flags = v at policy
    bv_decide
  · simp [put_apply]

/-- The element behind the test for a policy rule is removed. -/
private theorem cleanTake {keys : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (at_ : r 13 = vec) (count : r 3 = word keys) (small : keys < 64)
    (write : UserSpan p.writable vec 24) (first : r 0 = out) (end_ : r 6 = head + 24#64)
    (differ : (head + 24#64 == out) = false)
    (source : UserSpan p.readable head 24) (apart : DisjointRead (vec + 8#64) 8 head 24)
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨Part.clean.base + 109#64, r, f, m, fs⟩ (fun t => ∃ heap,
      heap = storeLE 8 m (vec + 8#64) head ∧
      if a = 0 then t.pc = evalEntry + 16385 ∧ t.fsBase = fs ∧ t.mem = heap ∧ t.regs 0 = out ∧
        t.regs 6 = head ∧ t.regs 3 = word (keys - 1) ∧ ∀ j ∈ [4, 5, 12, 13, 14, 15], t.regs j = r j
      else Calling sp fs (put r 3 (word (keys - 1))) heap (HeapService.delete).base
        (evalEntry + 16377) t ∧ t.regs 7 = a ∧ t.regs 6 = word c) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have s16 : UserSpan p.readable (head + 16#64) 8 := source.field 16 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  have fewer : BitVec.zeroExtend 64 (BitVec.truncate 32 (word keys +
      -(BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) &&& ~~~255#64 |||
        if decide (0 < (BitVec.truncate 32 (word keys)).toInt) = true then 1#64 else 0#64))) =
      word (keys - 1) := by
    clear count
    interval_cases keys <;> decide
  by_cases none : a = 0#64
  · x86_steps 4 linked ex room [top, at_, count, first, end_, differ, begin_, fewer, none,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 85
    exact ⟨by dsimp only; decide, _, .refl, _, rfl, by dsimp only; decide, rfl, rfl,
      by simp [put_apply, first], by simp [put_apply], by simp [put_apply], by simp [put_apply]⟩
  · have some : (a == 0#64) = false := by simpa using none
    have gap : DisjointRead (vec + 8#64) 8 (head + 16#64) 8 := apart.field 16 8 (by decide)
    x86_steps 4 linked ex room [top, at_, count, first, end_, differ, begin_, fewer, some,
      gap.read_store, stop_, Counts.span, Counts.distance, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte] 85
    refine ⟨by dsimp only [HeapService.base]; decide, _, .refl, _, rfl, ?_⟩
    rw [ite_eq_right none]
    refine ⟨⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16377#64 = Part.clean.base + 77#64 by decide], ?_, ?_⟩,
      ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    all_goals simp [calleeSaved, put_apply]

/-- One element is removed. An element with a block needs a release. -/
theorem cleanStep {keys : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (policy : (readLE m (sp + 160#64) 1).truncate 8 &&& 1#8 = 0#8) (at_ : r 13 = vec)
    (count : r 3 = word keys) (small : keys < 64)
    (write : UserSpan p.writable vec 24) (first : r 0 = out) (end_ : r 6 = head + 24#64)
    (differ : (head + 24#64 == out) = false)
    (source : UserSpan p.readable head 24) (apart : DisjointRead (vec + 8#64) 8 head 24)
    (begin_ : readLE m head 8 = a) (stop_ : readLE m (head + 16#64) 8 = a + word c) :
    CheckedArrives p ⟨evalEntry + 16391, r, f, m, fs⟩ (fun t => ∃ heap,
      heap = storeLE 8 m (vec + 8#64) head ∧
      if a = 0 then t.pc = evalEntry + 16385 ∧ t.fsBase = fs ∧ t.mem = heap ∧ t.regs 0 = out ∧
        t.regs 6 = head ∧ t.regs 3 = word (keys - 1) ∧ ∀ j ∈ [4, 5, 12, 13, 14, 15], t.regs j = r j
      else Calling sp fs (put r 3 (word (keys - 1))) heap (HeapService.delete).base
        (evalEntry + 16377) t ∧ t.regs 7 = a ∧ t.regs 6 = word c) := by
  have full := linked
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16391 = Part.clean.base + 91 by decide]
  x86_steps 1 linked ex room [top, frame, at_, count, first, end_]
  split
  · exact cleanTake full room top at_ count small write first end_ differ source apart begin_ stop_
  · have off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
        true := by decide
    x86_steps 1 linked ex room [top, frame, at_, count, first, end_, policy, off, ↓reduceIte]
    exact cleanTake full room top at_ count small write first end_ differ source apart begin_ stop_

/-- After a release both ends of the stack are loaded again. -/
theorem cleanReload (linked : Linked p m) (at_ : r 13 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (end_ : readLE m (vec + 8#64) 8 = last) :
    CheckedArrives p ⟨evalEntry + 16377, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16385 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = out ∧ t.regs 6 = last ∧
      ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  have r8' : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0' : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  rw [show evalEntry + 16377 = Part.clean.base + 77 by decide]
  x86_steps 1 linked ex room [at_, first, end_] 85
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
    by simp [calleeSaved, put_apply]⟩

/-- The loop runs once for each operand. -/
theorem cleanCount (linked : Linked p m) (left : r 15 = word n) (some : 0 < n) (small : n < 64) :
    CheckedArrives p ⟨evalEntry + 16385, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 1 then evalEntry + 16483 else evalEntry + 16391) ∧ t.fsBase = fs ∧
      t.mem = m ∧ t.regs 15 = word (n - 1) ∧
      ∀ j ∈ [0, 3, 4, 5, 6, 12, 13, 14], t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16385 = Part.clean.base + 85 by decide]
  x86_steps 1 linked ex room [left, Counts.low (show n < 2 ^ 32 by omega),
    lessOne some (show n < 2 ^ 32 by omega)] 91
  have pc : (if (word n == BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = true then
      Part.clean.base + 183#64 else Part.clean.base + 91#64) =
      if n = 1 then evalEntry + 16483 else evalEntry + 16391 := by
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = word 1 by decide,
      Counts.same (by omega) (by decide)]
    by_cases h : n = 1
    · simp only [h, ↓reduceIte, decide_true]
      decide
    · simp only [h, ↓reduceIte, decide_false, Bool.false_eq_true]
      decide
  rw [pc]
  have user : (if n = 1 then evalEntry + 16483 else evalEntry + 16391).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, rfl, rfl, by simp [put_apply]⟩

/-- The borrowed slot and registers are restored. The dummy element is left. -/
theorem cleanLeave (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (at_ : r 13 = vec) (differ : (r 6 == r 0) = false) :
    CheckedArrives p ⟨evalEntry + 16483, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16509 ∧ t.fsBase = fs ∧ t.mem = storeLE 8 m (sp + 160#64) vec ∧
      t.regs 12 = readLE m (sp + 56#64) 8 ∧ (t.regs 13).truncate 8 = (r 12).truncate 8 ∧
      ∀ j ∈ [0, 4, 5, 6, 14], t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16483 = Part.clean.base + 183 by decide]
  x86_steps 2 linked ex room [frame, at_, differ, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, ?_,
    by simp [put_apply]⟩
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
  bv_decide

end BtcLean.Impl.ISA.X86.Interpreter.Multi
