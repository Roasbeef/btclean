import BtcLean.Impl.ISA.X86.CheckSigSigEncoding
import BtcLean.Impl.ISA.X86.CheckSigKeyEncoding
import BtcLean.Impl.ISA.X86.InterpreterMultiDropCode

/-!
  # The walk through signatures and keys on x86-64

  The loop from +16840 compares the current signature with the current key.
  The frame holds the distance of the signature from the end of the stack at
  +56 and the number of signatures left at +48. R15 is the negative distance
  of the key.

  Checked claims:
  * The steps before, between and after the three calls of one iteration.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out last err : Word} {r : Nat → Word} {f : Flags}
  {count a b : Nat} {flags : Script.Flags}

/-- The code tests the answer of a rule through its low byte. -/
private theorem yes : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 (1#64 : Word)))) == 0#64) = false := by decide

private theorem no : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (BitVec.truncate 8 (0#64 : Word)))) == 0#64) = true := by decide

/-- The walk starts behind the last key. -/
theorem walkStart (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 16830, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16840 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = put r 15 (-word 2)) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16830 = Part.walk.base + 22 by decide]
  x86_steps 1 linked ex room [] 32
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The signature is checked first. -/
theorem walkHead (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (first : r 1 = out)
    (end_ : r 8 = out + word (24 * count)) (sigAt : readLE m (sp + 56#64) 4 = word a)
    (keyAt : r 15 = -word b) (flagsAt : readLE m (sp + 104#64) 4 = Eval.Consensus.argument flags)
    (errAt : readLE m (sp + 152#64) 8 = err)
    (pos : 0 < a) (le : a ≤ count) (few : a < 64) (pos' : 0 < b) (le' : b ≤ count)
    (small : count < 2 ^ 20) :
    CheckedArrives p ⟨evalEntry + 16840, r, f, m, fs⟩ (fun t =>
      Calling sp fs (put (put r 13 (out + word (24 * (count - a)))) 3
        (out + word (24 * (count - b)))) m sigRule (evalEntry + 17185) t ∧
      t.regs 7 = out + word (24 * (count - a)) ∧ t.regs 6 = Eval.Consensus.argument flags ∧
      t.regs 2 = err) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16840 = Part.walk.base + 32 by decide]
  x86_steps 3 linked ex room [top, frame, first, end_, sigAt, keyAt, flagsAt, errAt,
    Counts.distance,
    quotient (show count < 2 ^ 32 by omega), Counts.low (show a < 2 ^ 32 by omega), negative few,
    fromEnd le, inRange pos le (by omega), headerOffset, fromEnd' le', inRange' pos' le' (by omega),
    Eval.Consensus.move flags, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 17185#64 = Part.walk.base + 377#64 by decide], ?_, ?_⟩,
      ?_, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply]

/-- The key is checked next. -/
theorem walkKey (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (pass : r 0 = 1)
    (flagsAt : readLE m (sp + 104#64) 4 = Eval.Consensus.argument flags) :
    CheckedArrives p ⟨evalEntry + 17185, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m keyRule (evalEntry + 17221) t ∧ t.regs 7 = r 3 ∧
      t.regs 6 = Eval.Consensus.argument flags) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17185 = Part.walk.base + 377 by decide]
  x86_steps 2 linked ex room [top, frame, pass, flagsAt, yes, Eval.Consensus.move flags,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 17221#64 = Part.walk.base + 413#64 by decide], ?_, ?_⟩,
      ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply]

/-- A bad signature ends the opcode. -/
theorem walkRefuse (linked : Linked p m) (fail : r 0 = 0) :
    CheckedArrives p ⟨evalEntry + 17185, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16726 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17185 = Part.walk.base + 377 by decide]
  x86_steps 1 linked ex room [fail, no, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- A bad key ends the opcode. -/
theorem walkRefuseKey (linked : Linked p m) (fail : r 0 = 0) :
    CheckedArrives p ⟨evalEntry + 17221, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16726 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17221 = Part.walk.base + 413 by decide]
  x86_steps 1 linked ex room [fail, no, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The checker object receives both elements and the script code. -/
theorem walkAsk {checker table target version : Word} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (pass : r 0 = 1)
    (object : readLE m (sp + 72#64) 8 = checker) (first : readLE m checker 8 = table)
    (entry : readLE m table 8 = target) (read : UserSpan p.readable checker 8)
    (read2 : UserSpan p.readable table 8) (user : target.toNat < 2 ^ 47)
    (versionAt : readLE m (sp + 168#64) 4 = version) (known : version = 0 ∨ version = 1) :
    CheckedArrives p ⟨evalEntry + 17221, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m target (evalEntry + 17261) t ∧ t.regs 7 = checker ∧ t.regs 6 = r 13 ∧
      t.regs 2 = r 3 ∧ t.regs 1 = sp + 1024#64 ∧ t.regs 8 = version) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17221 = Part.walk.base + 413 by decide]
  x86_steps 2 linked ex room [top, frame, pass, object, first, entry, versionAt, yes,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨read2, by stack_access room⟩, user, _, .refl, ⟨rfl, rfl,
      by rw [linkSlot_eq, show evalEntry + 17261#64 = Part.walk.base + 453#64 by decide], ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]
  · simp [put_apply]
  · simp [put_apply]
  · simp [put_apply]
  · simp [put_apply]
  · rcases known with rfl | rfl <;> simp [put_apply]

private theorem yes' : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (1 : BitVec 8))) == 0) = false := by decide

private theorem no' : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
    (0 : BitVec 8))) == 0) = true := by decide

/-- The slots that a match changes. -/
def walkSlots : List (Word × Nat) := [(48#64, 4), (56#64, 4)]

/-- The test at the end of an iteration. -/
private theorem walkTest {keys left : Nat} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (frame : r 5 = sp + 1840#64)
    (leftAt : readLE m (sp + 48#64) 4 = word left) (keysAt : readLE m (sp + 44#64) 4 = word keys)
    (keyAt : r 15 = -word b) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (end_ : readLE m (vec + 8#64) 8 = last) (few : keys ≤ 20) (less : left ≤ 20)
    (le : b ≤ keys + 1) :
    CheckedArrives p ⟨Part.walk.base + 471#64, r, f, m, fs⟩ (fun t => t.mem = m ∧ t.fsBase = fs ∧
      (∀ j ∈ [4, 5, 12, 14], t.regs j = r j) ∧ t.regs 15 = -word (b + 1) ∧ t.regs 0 = out ∧
      t.regs 1 = out ∧ t.regs 3 = last ∧ t.regs 8 = last ∧
      (t.regs 13).truncate 8 = (if left ≤ keys + 1 - b then (1 : BitVec 8) else 0) ∧
      t.pc = if left = 0 ∨ keys + 1 - b < left then evalEntry + 17339 else evalEntry + 16840) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  have r8' : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0' : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have rest : BitVec.zeroExtend 64 (BitVec.truncate 32 (word keys + (-word b + 1#64))) =
      word (keys + 1 - b) := by
    rw [BitVec.add_comm (-word b), ← BitVec.add_assoc, Counts.add, fromEnd' le]
    exact Counts.low (by omega)
  have test := signedUpTo (n := left) (k := keys + 1 - b) (by omega) (by omega)
  have none := signedZero (n := left) (by omega)
  x86_steps 1 linked ex room [frame, leftAt, keysAt, keyAt, vecAt, first, end_,
    Counts.low (show keys < 2 ^ 32 by omega), rest, nextEnd,
    Counts.low (show left < 2 ^ 32 by omega), test, none, decide_eq_true_eq]
  have byte : BitVec.truncate 8
      (r 13 &&& ~~~255#64 ||| if left ≤ keys + 1 - b then 1#64 else 0#64) =
      if left ≤ keys + 1 - b then 1#8 else 0#8 := by
    split <;> bv_decide
  by_cases zero : left = 0
  · simp only [zero, ↓reduceIte, true_or]
    simp only [zero] at byte
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], by simp [put_apply],
      by simp [put_apply], by simp [put_apply], by simp [put_apply], by simp [put_apply],
      by
        rw [ite_eq_left (Nat.zero_le _)] at byte
        exact byte, by dsimp only; decide⟩
  simp only [zero, ↓reduceIte, false_or]
  x86_steps 1 linked ex room [byte]
  by_cases fits : left ≤ keys + 1 - b
  · simp only [fits, ↓reduceIte] at byte ⊢
    have on : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) == 0#64) =
        true := by decide
    simp only [on, ↓reduceIte, not_lt.mpr fits]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], by simp [put_apply],
      by simp [put_apply], by simp [put_apply], by simp [put_apply], by simp [put_apply], byte,
      by dsimp only; decide⟩
  · simp only [fits, ↓reduceIte] at byte ⊢
    have off : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
        false := by decide
    simp only [off, Bool.false_eq_true, ↓reduceIte, not_le.mp fits]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, by simp [put_apply], by simp [put_apply],
      by simp [put_apply], by simp [put_apply], by simp [put_apply], by simp [put_apply], byte,
      by dsimp only; decide⟩

/-- After the answer the walk goes to the next key. It stops when no signature
is left or when more signatures than keys are left. -/
theorem walkNext {ok : Bool} {keys left : Nat} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (frame : r 5 = sp + 1840#64)
    (bit : (r 0).truncate 8 = if ok then (1 : BitVec 8) else 0)
    (sigAt : readLE m (sp + 56#64) 4 = word a) (leftAt : readLE m (sp + 48#64) 4 = word left)
    (keysAt : readLE m (sp + 44#64) 4 = word keys) (keyAt : r 15 = -word b)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (end_ : readLE m (vec + 8#64) 8 = last)
    (apart : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 24)
    (few : keys ≤ 20) (some : 0 < left) (less : left ≤ 20) (small : a < 64) (le : b ≤ keys + 1) :
    CheckedArrives p ⟨evalEntry + 17261, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (spots sp walkSlots) m heap ∧ readLE heap (sp + 56#64) 4 = word (a + ok.toNat) ∧
      readLE heap (sp + 48#64) 4 = word (left - ok.toNat) ∧ t.mem = heap ∧ t.fsBase = fs ∧
      (∀ j ∈ [4, 5, 12, 14], t.regs j = r j) ∧ t.regs 15 = -word (b + 1) ∧ t.regs 0 = out ∧
      t.regs 1 = out ∧ t.regs 3 = last ∧ t.regs 8 = last ∧
      (t.regs 13).truncate 8 = (if left - ok.toNat ≤ keys + 1 - b then (1 : BitVec 8) else 0) ∧
      t.pc = if left - ok.toNat = 0 ∨ keys + 1 - b < left - ok.toNat then evalEntry + 17339
        else evalEntry + 16840) := by
  have full := linked
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17261 = Part.walk.base + 453 by decide]
  have r8' : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0' : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have v8 := apart.field 8 8 (by decide)
  have v0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := by
    simpa using apart.field 0 8 (by decide)
  have less1 := lessOne some (show left < 2 ^ 32 by omega)
  cases ok
  · x86_block linked
    simp only [Bool.false_eq_true, ↓reduceIte] at bit
    rw [bit]
    simp only [no', ↓reduceIte]
    refine joinPath (walkTest full room frame leftAt keysAt keyAt vecAt read first end_ few less
      le) (by decide) ?_
    rintro t ⟨mem, tls, kept, r15, r0, r1, r3, r8, bit13, pc⟩
    exact ⟨m, .refl, sigAt, leftAt, mem, tls, kept, r15, r0, r1, r3, r8, bit13, pc⟩
  · x86_block linked
    simp only [↓reduceIte] at bit
    rw [bit]
    simp only [yes', Bool.false_eq_true, ↓reduceIte]
    rw [show Part.walk.base + (453#64 + (2#64 + 2#64)) = Part.walk.base + 457#64 by decide]
    x86_block linked
    x86_norm [frame, sigAt]
    refine ⟨⟨room.load _ 4 (by decide), room.store _ 4 (by decide)⟩,
      (store_next linked ex (room.store _ 4 (by decide)) fun linked => ?_).2⟩
    x86_block linked
    x86_norm [frame, leftAt]
    refine ⟨⟨room.load _ 4 (by decide), room.store _ 4 (by decide)⟩,
      (store_next linked ex (room.store _ 4 (by decide)) fun linked => ?_).2⟩
    clear linked
    generalize hm : storeLE 4 _ (sp + 48#64) _ = m1
    have keep : Changes (spots sp walkSlots) m m1 := by
      rw [← hm]; unfold walkSlots; spot_changes
    have s1 : readLE m1 (sp + 56#64) 4 = word (a + 1) := by
      rw [← hm]; x86_norm [Counts.add, Counts.low (show a + 1 < 2 ^ 32 by omega)]
    have l1 : readLE m1 (sp + 48#64) 4 = word (left - 1) := by
      rw [← hm]; x86_norm [less1]
    clear hm
    have full := full.changes keep (room.spots (by decide))
    have inner := inFrame keep (by decide)
    have cell (o : Word) (n : Nat) (w : Word) (at_ : readLE m (sp + o) n = w)
        (gap : ∀ q ∈ walkSlots, ∀ i : Fin n, q.2 ≤ (o + BitVec.ofNat 64 i.val - q.1).toNat) :
        readLE m1 (sp + o) n = w := (keep.read (StackBlock.clearSpot sp _ _ gap)).trans at_
    refine joinPath (walkTest full room frame l1 (cell _ _ _ keysAt (by decide)) keyAt
      (cell _ _ _ vecAt (by decide)) read ((inner.read (.single v0)).trans first)
      ((inner.read (.single v8)).trans end_) few (by omega) le) (by decide) ?_
    rintro t ⟨mem, tls, kept, r15, r0, r1, r3, r8, bit13, pc⟩
    exact ⟨m1, keep, s1, l1, mem, tls, kept, r15, r0, r1, r3, r8, bit13, pc⟩

/-- The walk is over. The next loop drops the operands. -/
theorem walkDone {total : Nat} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (totalAt : readLE m (sp + 40#64) 4 = word total)
    (small : total < 64) (some : 0 < total) :
    CheckedArrives p ⟨evalEntry + 17339, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 16325 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs 15 = word (total - 1) ∧
      t.regs 6 = r 3 ∧ ∀ j ∈ [0, 4, 5, 12, 13, 14], t.regs j = r j) := by
  have ex := (linked_part linked .walk).2
  replace linked := (linked_part linked .walk).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 17339 = Part.walk.base + 531 by decide]
  have less := lessOne some (show total < 2 ^ 32 by omega)
  x86_steps 1 linked ex room [frame, totalAt, Counts.low (show total < 2 ^ 32 by omega), less]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
    by simp [put_apply]⟩

end BtcLean.Impl.ISA.X86.Interpreter.Multi
