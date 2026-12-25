import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.InterpreterAnswerCode
import BtcLean.Impl.ISA.X86.InterpreterMultiCleanCode

/-!
  # The end of CHECKMULTISIG on x86-64

  One element is left from the operands. The rule about it is part of
  consensus since BIP147. Then the answer replaces it, and CHECKMULTISIGVERIFY
  removes a true answer again. At the end the script code is released.

  Checked claims:
  * The steps from +16509 to the end of the opcode, for both answers and for
    the errors.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp vec out head a data err alt altEnd opcode : Word}
  {r : Nat → Word} {f : Flags} {c n cap count : Nat} {flags : Script.Flags}

/-- A flag in the first byte of a stored word. -/
private theorem firstByte (m : Memory) (b : Word) :
    (readLE m b 1).truncate 8 = ((readLE m b 4).truncate 8 : BitVec 8) := by
  have one := readLE_byte m b (w := 1) (i := 0) (by decide) (by decide)
  have four := readLE_byte m b (w := 4) (i := 0) (by decide) (by decide)
  rw [Nat.mul_zero, BitVec.ushiftRight_zero] at one four
  exact one.trans four.symm

/-- The flag of the rule about the last operand. -/
private theorem dummyFlag (flags : Script.Flags) :
    ((Eval.Consensus.argument flags).truncate 8 &&& 16#8 : BitVec 8) =
      if flags.nullDummy then 16#8 else 0#8 := by
  cases flags
  decide +revert +kernel

/-- The size of the stack is tested before the last operand is read. -/
theorem dummyEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (flagsAt : readLE m (sp + 104#64) 4 = Eval.Consensus.argument flags) (first : r 0 = out)
    (end_ : r 6 = out + word (24 * count)) (some : 0 < count) (small : count < 2 ^ 20) :
    CheckedArrives p ⟨evalEntry + 16509, r, f, m, fs⟩ (fun t =>
      if flags.nullDummy then
        Calling sp fs (put r 15 (word (24 * count))) m coreAMD64StackRangeBase
          (evalEntry + 16557) t ∧
          t.regs 7 = out ∧ t.regs 6 = out + word (24 * count) ∧ t.regs 2 = word (count - 1)
      else t.pc = evalEntry + 16585 ∧ t.fsBase = fs ∧ t.mem = m ∧
        ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16509 = Part.clean.base + 209 by decide]
  have off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
      true := by decide
  have on : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 16#8)) == 0#64) =
      false := by decide
  have minus : word count + 18446744073709551615#64 = word (count - 1) := by
    obtain ⟨j, rfl⟩ : ∃ j, count = j + 1 := ⟨count - 1, by omega⟩
    rw [← Counts.add, BitVec.add_assoc, show word 1 + 18446744073709551615#64 = 0 by decide]
    exact BitVec.add_zero _
  cases mode : flags.nullDummy
  · x86_steps 1 linked ex room [frame, firstByte, flagsAt, dummyFlag, mode, off,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun _ _ => rfl⟩
  · x86_steps 2 linked ex room [top, frame, firstByte, flagsAt, dummyFlag, mode, on, first, end_,
      Counts.distance, quotient (show count < 2 ^ 32 by omega), minus, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16557#64 = Part.clean.base + 257#64 by decide], ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    all_goals simp [calleeSaved, put_apply, end_]

/-- A nonempty element ends the opcode. -/
theorem dummyTest (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (read : UserSpan p.readable vec 24) (first : readLE m vec 8 = out)
    (size : r 15 = word (24 * (count + 1))) (at_ : head = out + word (24 * count))
    (source : UserSpan p.readable head 24) (begin_ : readLE m head 8 = a)
    (stop_ : readLE m (head + 8#64) 8 = a + word n) (small : n < 2 ^ 32) :
    CheckedArrives p ⟨evalEntry + 16557, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 0 then evalEntry + 16585 else evalEntry + 16788) ∧ t.fsBase = fs ∧
      t.mem = m ∧ ∀ j ∈ 4 :: calleeSaved, t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  have r0' : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  rw [show evalEntry + 16557 = Part.clean.base + 257 by decide]
  have at0 : out + (word (24 * (count + 1)) + 18446744073709551592#64) = head := by
    rw [at_, show 24 * (count + 1) = 24 * count + 24 by ring, ← Counts.add, BitVec.add_assoc,
      show word 24 + 18446744073709551592#64 = 0 by decide]
    exact congrArg (out + ·) (BitVec.add_zero _)
  have at8 : out + (word (24 * (count + 1)) + 18446744073709551600#64) = head + 8#64 := by
    rw [at_, show 24 * (count + 1) = 24 * count + 24 by ring, ← Counts.add, BitVec.add_assoc,
      show word 24 + 18446744073709551600#64 = 8#64 by decide, BitVec.add_assoc]
  x86_steps 1 linked ex room [frame, vecAt, first, size, at0, at8, begin_, stop_]
  have pc : (if (!a + word n == a) = true then Part.clean.base + 488#64
      else Part.clean.base + 285#64) =
      if n = 0 then evalEntry + 16585 else evalEntry + 16788 := by
    by_cases h : n = 0
    · subst h
      simp only [word, BitVec.ofNat_eq_ofNat, BitVec.add_zero, beq_self_eq_true, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      decide
    · rw [Counts.differ a (n := n) (by omega) (by omega)]
      simp only [h, Bool.not_false, ↓reduceIte]
      decide
  rw [pc]
  have user : (if n = 0 then evalEntry + 16585 else evalEntry + 16788).toNat < 2 ^ 47 := by
    split <;> decide
  exact ⟨user, _, .refl, rfl, rfl, rfl, by simp [calleeSaved, put_apply]⟩

/-- The element is removed by popstack. -/
theorem dummyPop (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec) :
    CheckedArrives p ⟨evalEntry + 16585, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64PopStackBase (evalEntry + 16597) t ∧ t.regs 7 = vec) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16585 = Part.clean.base + 285 by decide]
  x86_steps 1 linked ex room [top, frame, vecAt]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16597#64 = Part.clean.base + 297#64 by decide], ?_, ?_⟩,
      ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply]

/-- The answer is pushed from one of two static vectors. -/
theorem answerPush {ok : Bool} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (bit : (r 13).truncate 8 = if ok then (1 : BitVec 8) else 0) :
    CheckedArrives p ⟨evalEntry + 16597, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64StackPushBase (if ok then evalEntry + 16682 else evalEntry + 16621)
        t ∧ t.regs 7 = vec ∧ t.regs 6 = answerAt ok) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16597 = Part.clean.base + 297 by decide]
  have off : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) == 0#64) =
      false := by decide
  have on : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) == 0#64) =
      true := by decide
  cases ok
  · simp only [Bool.false_eq_true, ↓reduceIte] at bit ⊢
    x86_steps 2 linked ex room [top, frame, vecAt, bit, off, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16621#64 = Part.clean.base + 321#64 by decide], ?_, ?_⟩,
      ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]
    · simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
      decide
  · simp only [↓reduceIte] at bit ⊢
    x86_steps 2 linked ex room [top, frame, vecAt, bit, on, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16682#64 = Part.clean.base + 382#64 by decide], ?_, ?_⟩,
      ?_, ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]
    · simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte]
      decide

/-- The byte of OP_CHECKMULTISIG or OP_CHECKMULTISIGVERIFY. -/
def codeOf (verify : Bool) : Word := if verify then 175#64 else 174#64

/-- After a true answer CHECKMULTISIGVERIFY calls popstack once more. -/
theorem afterTrue {verify : Bool} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (opcode : readLE m (sp + 180#64) 4 = codeOf verify) :
    CheckedArrives p ⟨evalEntry + 16682, r, f, m, fs⟩ (fun t =>
      if verify then
        Calling sp fs r m coreAMD64PopStackBase (evalEntry + 16706) t ∧ t.regs 7 = vec
      else t.pc = evalEntry + 16633 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16682 = Part.clean.base + 382 by decide]
  cases verify
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (codeOf false)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 175#64)) = false := by decide
    x86_steps 1 linked ex room [frame, opcode, test, Bool.not_false, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (codeOf true)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 175#64)) = true := by decide
    x86_steps 2 linked ex room [top, frame, vecAt, opcode, test, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16706#64 = Part.clean.base + 406#64 by decide], ?_, ?_⟩,
      ?_⟩
    · rw [linkSlot_eq]; rfl
    all_goals simp [calleeSaved, put_apply]

/-- The second removal is followed by the release. -/
theorem afterPop (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 16706, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16633 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16706 = Part.clean.base + 406 by decide]
  x86_steps 1 linked ex room [] 333
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- After a false answer CHECKMULTISIGVERIFY fails. -/
theorem afterFalse {verify : Bool} (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) (opcode : readLE m (sp + 180#64) 4 = codeOf verify) :
    CheckedArrives p ⟨evalEntry + 16621, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧
      if verify then t.pc = evalEntry + 16726 ∧ t.mem = storeLE 4 m err 12
      else t.pc = evalEntry + 16633 ∧ t.mem = m) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  have null : (err == 0#64) = false := by simpa using some
  rw [show evalEntry + 16621 = Part.clean.base + 321 by decide]
  cases verify
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (codeOf false)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 175#64)) = false := by decide
    x86_steps 1 linked ex room [frame, opcode, test, Bool.false_eq_true, ↓reduceIte] 333
    exact ⟨by dsimp only; decide, _, .refl, rfl, fun _ _ => rfl, by dsimp only; decide, rfl⟩
  · have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (codeOf true)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 175#64)) = true := by decide
    x86_steps 3 linked ex room [frame, opcode, test, errAt, null, Bool.false_eq_true, ↓reduceIte]
      426
    exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [calleeSaved, put_apply],
      by dsimp only; decide, rfl⟩

/-- A nonempty extra element is an error. -/
theorem dummyFail (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (errAt : readLE m (sp + 152#64) 8 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 16788, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧
      (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ t.pc = evalEntry + 16726 ∧
      t.mem = storeLE 4 m err 27) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  have null : (err == 0#64) = false := by simpa using some
  rw [show evalEntry + 16788 = Part.clean.base + 488 by decide]
  x86_steps 3 linked ex room [frame, errAt, null, Bool.false_eq_true, ↓reduceIte] 426
  exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [calleeSaved, put_apply],
    by dsimp only; decide, rfl⟩

/-- The script code is released at the end of the opcode. -/
theorem release (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (field : readLE m (sp + 1052#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 31) (ptr : cap ≠ 0 → readLE m (sp + 1024#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 16633, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = evalEntry + 638 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else Calling sp fs r m (HeapService.free).base (evalEntry + 16658) t ∧ t.regs 7 = data) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16633 = Part.clean.base + 333 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 1 linked ex room [frame, field, low, value, direct, short, Counts.low28, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    x86_steps 2 linked ex room [top, frame, field, ptr, low, value, direct, Counts.biased,
      Counts.low28, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16658#64 = Part.clean.base + 358#64 by decide], ?_, ?_⟩,
      ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

/-- The end of the opcode after the release. -/
theorem released (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 16658, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 638 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16658 = Part.clean.base + 358 by decide]
  x86_steps 1 linked ex room []
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- The common exit gets the alternative stack in its registers. -/
theorem failed (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (frame : r 5 = sp + 1840#64) (altAt : readLE m (sp + 320#64) 8 = alt)
    (altEndAt : readLE m (sp + 328#64) 8 = altEnd) :
    CheckedArrives p ⟨evalEntry + 16735, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 1344 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 13 = altEnd ∧ t.regs 15 = alt ∧
      ∀ j ∈ [4, 5, 12, 14], t.regs j = r j) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16735 = Part.clean.base + 435 by decide]
  x86_steps 1 linked ex room [frame, altAt, altEndAt]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl, rfl,
    by simp [put_apply]⟩

/-- It is reached from here after the release. -/
theorem failedBack (linked : Linked p m) :
    CheckedArrives p ⟨evalEntry + 16766, r, f, m, fs⟩ (fun t => t.pc = evalEntry + 16735 ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16766 = Part.clean.base + 466 by decide]
  x86_steps 1 linked ex room [] 435
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- After an error the script code is released as well. -/
theorem failedFree (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (field : readLE m (sp + 1052#64) 4 = word (sizeField cap n)) (inline : cap = 0 → n ≤ 28)
    (small : n < 2 ^ 31) (ptr : cap ≠ 0 → readLE m (sp + 1024#64) 8 = data) :
    CheckedArrives p ⟨evalEntry + 16726, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = evalEntry + 16735 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else Calling sp fs r m (HeapService.free).base (evalEntry + 16766) t ∧ t.regs 7 = data) := by
  have ex := (linked_part linked .clean).2
  replace linked := (linked_part linked .clean).1
  simp only [Part.image] at linked ex
  rw [show evalEntry + 16726 = Part.clean.base + 426 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at field
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 1 linked ex room [frame, field, low, value, direct, short, Counts.low28, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte] 435
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at field
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    x86_steps 2 linked ex room [top, frame, field, ptr, low, value, direct, Counts.biased,
      Counts.low28, Bool.not_false, Bool.false_eq_true, ↓reduceIte] 435
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq, show evalEntry + 16766#64 = Part.clean.base + 466#64 by decide], ?_, ?_⟩,
      ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

end BtcLean.Impl.ISA.X86.Interpreter.Multi
