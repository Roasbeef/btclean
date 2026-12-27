import BtcLean.Impl.ISA.CoreNumberImages
import BtcLean.Impl.ISA.X86.InterpreterBinaryCode
import BtcLean.Impl.ISA.X86.InterpreterCheckCode

/-!
  # The code of OP_CHECKSIGADD in a tapscript on x86-64

  The handler reads the middle operand as a number, passes the signature
  and the key to EvalChecksig, removes the three operands and pushes the
  number plus the answer.

  Checked claims:
  * `sigAddShort`: a stack with fewer than three elements gives the status
    17.
  * `sigAddEnter`: otherwise the middle element goes to the constructor of
    `CScriptNum`.
  * `sigAddCall`: then the signature and the key go to EvalChecksig.
  * `sigAddReturned`, `sigAddPop`: a false return ends the script, a true
    one removes the three operands.
  * `sigAddSerialize`: the number plus the answer byte is pushed.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

private def testRaw := isa_region coreAMD64EvalScript 5483 81
private def readRaw := isa_region coreAMD64EvalScript 20412 34
private def fewRaw := isa_region coreAMD64EvalScript 10549 44
private def callRaw := isa_region coreAMD64EvalScript 20446 100
private def backRaw := isa_region coreAMD64EvalScript 20546 137

private def testCode := testRaw.val
private def readCode := readRaw.val
private def fewCode := fewRaw.val
private def callCode := callRaw.val
private def backCode := backRaw.val

private def testPart : Slice := ⟨5483, testCode, _, by decide +kernel, testRaw.property⟩
private def readPart : Slice := ⟨20412, readCode, _, by decide +kernel, readRaw.property⟩
private def fewPart : Slice := ⟨10549, fewCode, _, by decide +kernel, fewRaw.property⟩
private def callPart : Slice := ⟨20446, callCode, _, by decide +kernel, callRaw.property⟩
private def backPart : Slice := ⟨20546, backCode, _, by decide +kernel, backRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp err altHi altLo vec out : Word}
  {r g : Nat → Word} {f : Flags} {count : Nat}

/-- The unsigned test of the size of a short stack. -/
private theorem few_bytes (few : count ≤ 2) :
    (decide ((word (24 * count)).toNat < (48#64).toNat) || word (24 * count) == 48#64) = true := by
  rcases (by omega : count = 0 ∨ count = 1 ∨ count = 2) with rfl | rfl | rfl <;> decide

/-- The version test of a tapscript. -/
private theorem tapscript_test : (decide ((BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat <
    (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat) ||
    BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = false := by decide

/-- In a tapscript OP_CHECKSIGADD fails on a stack with fewer than three
elements. -/
theorem sigAddShort (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (versionAt : readLE m (sp + 168#64) 4 = 3#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * count))
    (few : count ≤ 2) (errAt : readLE m (sp + 152#64) 8 = err)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi)
    (some : err ≠ 0) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 5483, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      FailedAt fs sp (r 12) altHi altLo (storeLE 4 heap err 17) t) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have null : (err == 0#64) = false := by simpa using some
  have test := few_bytes few
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, versionAt, tapscript_test, Bool.false_eq_true,
    ↓reduceIte]
  x86_steps 1 code ex room [top, frame, vecAt, first, last]
  x86_steps 1 code ex room [top, frame, Counts.span, Counts.distance, test, ↓reduceIte]
  have built : Changes (StackBlock.spots sp [(56#64, 8)]) m
      (storeLE 8 m (sp + 56#64) (out + word (24 * count))) := by spot_changes
  have now := linked.changes built (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
  refine enterSlice fewPart fewCode 0 now rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [top, frame, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, _, built, by dsimp only; decide, rfl, top, frame, rfl,
    rfl, rfl, rfl, rfl⟩

/-- Otherwise it first reads the middle operand. -/
theorem sigAddEnter (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (versionAt : readLE m (sp + 168#64) 4 = 3#64)
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000000)
    (minimal : readLE m (sp + 67#64) 1 = 0) :
    CheckedArrives p ⟨evalEntry + 5483, r, f, m, fs⟩ (fun t => ∃ heap g,
      Changes (StackBlock.spots sp [(56#64, 8)]) m heap ∧
      Calling sp fs g heap coreAMD64ReadNumberBase (evalEntry + 20446) t ∧
      t.regs 7 = sp + 264#64 ∧ t.regs 6 = out + word (24 * (count + 1)) ∧ t.regs 2 = 0 ∧
      t.regs 1 = 4 ∧ g 3 = out + word (24 * count) ∧ g 5 = sp + 1840#64 ∧ g 12 = r 12) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  have size : (word (24 * (count + 3))).toNat = 24 * (count + 3) := Counts.value (by omega)
  have test : (decide ((word (24 * (count + 3))).toNat < (48#64).toNat) ||
      word (24 * (count + 3)) == 48#64) = false := by
    rw [size, Bool.or_eq_false_iff]
    refine ⟨decide_eq_false (by simp; omega), beq_false_of_ne fun same => ?_⟩
    have := congrArg BitVec.toNat same
    rw [size] at this
    simp at this
    omega
  have headers := headerCount (out := 0) (count := count + 3) (by omega)
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, versionAt, tapscript_test, Bool.false_eq_true,
    ↓reduceIte]
  x86_steps 1 code ex room [top, frame, vecAt, first, last, Counts.span, Counts.distance, test,
    Bool.false_eq_true, ↓reduceIte]
  have number : (word (24 * (count + 3))).sshiftRight 3 * 12297829382473034411#64 =
      word (count + 3) := by simpa using headers
  have more : decide ((word (count + 3) + 18446744073709551613#64).toNat <
      (word (count + 3)).toNat) = true := by
    rw [decide_eq_true_iff, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    simp only [BitVec.reduceToNat]
    omega
  x86_steps 1 code ex room [top, frame, Counts.span, Counts.distance, test, Bool.false_eq_true,
    number, more, ↓reduceIte]
  x86_steps 1 code ex room [top, frame, more, ↓reduceIte]
  have built : Changes (StackBlock.spots sp [(56#64, 8)]) m
      (storeLE 8 m (sp + 56#64) (out + word (24 * (count + 3)))) := by spot_changes
  have now := linked.changes built (List.forall_mem_singleton.mpr (room.store 56#64 8 (by decide)))
  refine enterSlice readPart readCode 0 now rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, minimal]
  have place1 : out + (word (24 * (count + 3)) + 18446744073709551568#64) =
      out + word (24 * (count + 1)) := by
    rw [show 24 * (count + 3) = 24 * (count + 1) + 48 from by ring, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  have place0 : out + (word (24 * (count + 3)) + 18446744073709551544#64) =
      out + word (24 * count) := by
    rw [show 24 * (count + 3) = 24 * count + 72 from by ring, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  exact ⟨by dsimp only; decide, _, .refl, _, _, built, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, place1, rfl, rfl,
    place0, frame, rfl⟩

/-- The frame slots that the call uses, with its four stack arguments. -/
def sigAddSlots : List (Word × Nat) :=
  [(56#64, 8), (179#64, 1), (18446744073709551584#64, 32)]

/-- After the number the handler passes the signature and the key to
EvalChecksig. -/
theorem sigAddCall {flags err checker exec : Word} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (sig : r 3 = out + word (24 * count))
    (vecAt : readLE m (sp + 160#64) 8 = vec) (read : UserSpan p.readable vec 24)
    (first : readLE m vec 8 = out)
    (last : readLE m (vec + 8#64) 8 = out + word (24 * (count + 3))) (small : count ≤ 8000000)
    (flagsAt : readLE m (sp + 104#64) 4 = flags) (errAt : readLE m (sp + 152#64) 8 = err)
    (checkerAt : readLE m (sp + 72#64) 8 = checker) (execAt : readLE m (sp + 80#64) 8 = exec) :
    CheckedArrives p ⟨evalEntry + 20446, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (StackBlock.spots sp sigAddSlots) m heap ∧
      Calling (sp - 32#64) fs r heap coreAMD64EvalCheckSigBase (evalEntry + 20546) t ∧
      t.regs 7 = out + word (24 * count) ∧ t.regs 6 = out + word (24 * (count + 2)) ∧
      t.regs 9 = (flags.truncate 32).zeroExtend 64 ∧
      readLE t.mem (sp - 32#64) 8 = checker ∧ readLE t.mem (sp - 24#64) 4 = 3#64 ∧
      readLE t.mem (sp - 16#64) 8 = err ∧ readLE t.mem (sp - 8#64) 8 = sp + 179#64 ∧
      t.regs 8 = exec) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r0 : UserSpan p.readable vec 8 := by simpa using read.field 0 8 (by decide)
  refine enterSlice callPart callCode 0 linked rfl (by decide) fun code ex => ?_
  have size : (word (24 * (count + 3))).toNat = 24 * (count + 3) := Counts.value (by omega)
  have full : (out + word (24 * (count + 3)) == out) = false := by
    refine beq_false_of_ne fun same => ?_
    have zero : word (24 * (count + 3)) = 0#64 := BitVec.self_eq_add_right.mp same.symm
    have := congrArg BitVec.toNat zero
    rw [size] at this
    simp at this
  x86_steps 1 code ex room [top, frame, vecAt, first, last]
  x86_steps 1 code ex room [top, frame, Counts.span, Counts.distance, full, Bool.false_eq_true,
    ↓reduceIte]
  x86_steps 1 code ex room [top, frame, flagsAt]
  x86_steps 1 code ex room [top, frame, flagsAt, errAt, checkerAt, execAt, sig]
  x86_steps 1 code ex room [top, frame, flagsAt, errAt, checkerAt, execAt, sig]
  refine ⟨⟨room.load _ 8 (by decide), room.store _ 8 (by decide)⟩,
    (store_next code ex (room.store _ 8 (by decide)) fun code => ?_).2⟩
  x86_steps 1 code ex room [top, frame, flagsAt, errAt, checkerAt, execAt, sig]
  x86_steps 1 code ex room [top, frame, flagsAt, errAt, checkerAt, execAt, sig]
  refine ⟨⟨room.load _ 8 (by decide), room.store _ 8 (by decide)⟩,
    (store_next code ex (room.store _ 8 (by decide)) fun code => ?_).2⟩
  x86_steps 1 code ex room [top, frame, flagsAt, errAt, checkerAt, execAt, sig]
  have below : sp + 18446744073709551584#64 - 8 = sp + 18446744073709551576#64 := by bv_omega
  have built : Changes (StackBlock.spots sp sigAddSlots) m (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 (storeLE 1 (storeLE 8 m (sp + 56#64) (out + word (24 * (count + 3))))
      (sp + 179#64) (BitVec.zeroExtend 64 1#8)) (sp + 18446744073709551608#64) (sp + 179#64))
      (sp + 18446744073709551600#64) err) (sp + 18446744073709551592#64) 3#64)
      (sp + 18446744073709551584#64) checker) := by spot_changes
  have key : out + (word (24 * (count + 3)) + 18446744073709551592#64) =
      out + word (24 * (count + 2)) := by
    rw [show 24 * (count + 3) = 24 * (count + 2) + 24 from by ring, ← Counts.add, BitVec.add_assoc]
    exact congrArg (out + ·) (BitVec.add_zero _)
  refine ⟨by dsimp only; decide, _, .refl, _, built, ⟨by dsimp only; decide, rfl, ?_, ?_, ?_⟩,
    rfl, key, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · rw [below]
    rfl
  · rw [below]
    rfl
  · simp [calleeSaved, put_apply]
  · x86_norm [top]
  · x86_norm [low_half]
    bv_decide
  · x86_norm [top]
  · x86_norm [top]

/-- The answer of EvalChecksig decides what follows. After a check the
handler removes the top operand first. -/
theorem sigAddReturned {returned : Bool} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp - 32#64) (frame : r 5 = sp + 1840#64)
    (answer : (r 0).truncate 8 = if returned then 1#8 else 0#8)
    (vecAt : readLE m (sp + 160#64) 8 = vec)
    (alt : readLE m (sp + 320#64) 8 = altLo) (altEnd : readLE m (sp + 328#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 20546, r, f, m, fs⟩ (fun t =>
      if returned then ∃ g, Calling sp fs g m coreAMD64PopStackBase (evalEntry + 20572) t ∧
        t.regs 7 = vec ∧ g 14 = vec ∧ g 3 = r 3 ∧ g 5 = r 5 ∧ g 12 = r 12
      else FailedAt fs sp (r 12) altHi altLo m t) := by
  refine enterSlice backPart backCode 0 linked rfl (by decide) fun code ex => ?_
  cases returned
  · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 0#8)) ==
        0#64) = true := by decide
    x86_steps 2 code ex room [top, frame, answer, test, alt, altEnd, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl, rfl,
      ?_, rfl⟩
    simp only [put_apply, show (14 : Nat) ≠ 15 by decide, show (14 : Nat) ≠ 13 by decide,
      show (14 : Nat) ≠ 4 by decide, ↓reduceIte]
    bv_decide
  · simp only [↓reduceIte] at answer ⊢
    have test : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 1#8)) ==
        0#64) = false := by decide
    x86_steps 2 code ex room [top, frame, answer, test, vecAt, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, rfl, frame,
      rfl⟩

/-- The second and the third operand are removed in the same way. -/
theorem sigAddPop {a : Word} (place : a = evalEntry + 20572 ∨ a = evalEntry + 20580)
    (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp)
    (at_ : r 14 = vec) :
    CheckedArrives p ⟨a, r, f, m, fs⟩ (fun t =>
      ∃ g, Calling sp fs g m coreAMD64PopStackBase (a + 8#64) t ∧ t.regs 7 = vec ∧
        g 14 = vec ∧ g 3 = r 3 ∧ g 5 = r 5 ∧ g 12 = r 12) := by
  rcases place with rfl | rfl
  · refine enterSlice backPart backCode 26 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, at_]
    exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, at_, rfl, rfl,
      rfl⟩
  · refine enterSlice backPart backCode 34 linked rfl (by decide) fun code ex => ?_
    x86_steps 1 code ex room [top, at_]
    exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, at_, rfl, rfl,
      rfl⟩

/-- The push of the sum after the serialization. -/
private theorem sigAddPush {E : EvalCall} (frame : g 5 = E.sp + 1840#64)
    (script : g 12 = E.script) (slot : g 3 = E.sp + 992#64) (at_ : g 14 = E.vec)
    (room : StackRoom p 65760 1856 0 E.sp) :
    PushCode p fs E 992#64 g (evalEntry + 20617) (evalEntry + 20628) (evalEntry + 638) := by
  intro w site linked _
  obtain ⟨pcW, r, f, m, fsW⟩ := w
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans frame
  have r3 := regs.1.trans slot
  have r12 := regs.2.2.1.trans script
  have r14 := regs.2.2.2.2.1.trans at_
  refine enterSlice backPart backCode 71 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, r3, r14]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl,
    by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro x site linked _ null
  obtain ⟨pcW, r', f, m, fsW⟩ := x
  obtain ⟨pc, top, kept, tls, df⟩ := site
  dsimp only at *
  subst pc tls
  have regs := calleeSaved_all.mp kept
  have r5 := regs.2.1.trans r5
  have r12 := regs.2.2.1.trans r12
  refine enterSlice backPart backCode 82 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, r5, null, beq_self_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top, r5, r12, rfl⟩

/-- The sum goes to CScriptNum::serialize. -/
theorem sigAddSerialize {E : EvalCall} {b n : Word} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 E.sp) (top : r 4 = E.sp) (frame : r 5 = E.sp + 1840#64)
    (script : r 12 = E.script) (at_ : r 14 = E.vec)
    (bitAt : readLE m (E.sp + 179#64) 1 = b) (numAt : readLE m (E.sp + 264#64) 8 = n) :
    CheckedArrives p ⟨evalEntry + 20588, r, f, m, fs⟩ (fun t => ∃ g,
      Calling E.sp fs g m coreAMD64ScriptNumBase (evalEntry + 20617) t ∧
      t.regs 7 = E.sp + 992#64 ∧ t.regs 6 = b + n ∧
      PushCode p fs E 992#64 g (evalEntry + 20617) (evalEntry + 20628) (evalEntry + 638)) := by
  refine enterSlice backPart backCode 42 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, bitAt, numAt]
  exact ⟨by dsimp only; decide, _, .refl, _, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, fun _ _ => rfl⟩, rfl, rfl,
    sigAddPush frame script rfl at_ room⟩

end BtcLean.Impl.ISA.X86.Interpreter
