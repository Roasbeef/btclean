import BtcLean.Impl.ISA.X86.InterpreterTuckSaveCode

/-!
  # The second block of OP_TUCK on x86-64

  The code compares the end of the stack with the end of the outer block. A
  full stack needs a call. With room the code asks for a block and copies the
  contents of the vector in the frame to it.

  Checked claims:
  * The machine steps up to the place where the headers move.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def testRaw := isa_region coreAMD64EvalScript 6119 42
private def testCode := testRaw.val
private def testPart : Slice := ⟨6119, testCode, _, by decide +kernel, testRaw.property⟩

private def zeroRaw := isa_region coreAMD64EvalScript 9496 27
private def zeroCode := zeroRaw.val
private def zeroPart : Slice := ⟨9496, zeroCode, _, by decide +kernel, zeroRaw.property⟩

private def roomRaw := isa_region coreAMD64EvalScript 8663 62
private def roomCode := roomRaw.val
private def roomPart : Slice := ⟨8663, roomCode, _, by decide +kernel, roomRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 10769 16
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨10769, byteCode, _, by decide +kernel, byteRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out a b : Word} {r g : Nat → Word}
  {f : Flags} {count cap n : Nat}

/-- The code after the test for a full stack. A full stack goes to a call that
inserts the copy. Otherwise the code asks for a second block. -/
def TuckTested (fs sp vec head : Word) (n : Nat) (full : Prop) [Decidable full] (g : Nat → Word)
    (m : Memory) (t : State) : Prop :=
  if full then Calling sp fs g m growEntry (evalEntry + 6161) t ∧ t.regs 7 = vec ∧
    t.regs 6 = head ∧ t.regs 2 = sp + 832#64
  else (g 14 = head ∧ g 3 = word n ∧ (n = 0 → g 13 = 0)) ∧ Requested fs sp g 8725 8678 n m t

/-- The test for a full stack. -/
theorem tuckTest (body : Body p m sp vec out (count + 2) cap) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64) (short : n ≤ 520)
    (at_ : TuckCopied vec (out + word (24 * (count + 2))) (out + word (24 * cap)) n r) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 (if n = 0 then 9496 else 6119), r, f, m, fs⟩
      (fun t => ∃ g, g 5 = r 5 ∧ g 12 = r 12 ∧
        TuckTested fs sp vec (out + word (24 * count)) n (count + 2 = cap) g m t) := by
  obtain ⟨linked, room, vecAt, read, -, away, first, last, stop, fits, small, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  have r16 : UserSpan p.readable (vec + 16#64) 8 := read.field 16 8 (by decide)
  have test := placeFull (out := out) fits small
  have head : out + word (24 * (count + 2)) + 18446744073709551568#64 = out + word (24 * count) :=
    ((BitVec.add_assoc ..).trans (back_from (k := 2) rfl _)).trans (BitVec.add_zero _)
  obtain ⟨q14, q2, q3, zero⟩ := at_
  rw [head] at q14
  unfold TuckTested
  by_cases none : n = 0
  · subst none
    obtain ⟨q7, q13⟩ := zero rfl
    simp only [↓reduceIte]
    refine enterSlice zeroPart zeroCode 0 linked rfl (by decide) fun code ex => ?_
    by_cases full : count + 2 = cap
    · x86_steps 1 code ex room [q2, q7, full, beq_self_eq_true, ↓reduceIte]
      refine enterSlice testPart testCode 17 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [top, frame, vecAt, q14]
      exact ⟨by dsimp only; decide, _, .refl, put r 13 (sp + 832#64), by simp [put_apply, frame],
        by simp [put_apply], ⟨by dsimp only [growEntry]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, by simp [put_apply]⟩
    · x86_steps 3 code ex room [q2, q7, q3, test, full, decide_false, Bool.false_eq_true,
        ↓reduceIte, show ((word 0 == 0#64) = true) by decide, Bool.not_true]
      exact ⟨by dsimp only; decide, _, .refl, put r 3 0, by simp [put_apply], by simp [put_apply],
        ⟨by simp [put_apply, q14], by simp [put_apply, word], by simp [put_apply, q13]⟩, by
          rw [Requested, ite_eq_left rfl]
          exact ⟨⟨by dsimp only; decide, rfl, top, by same_regs [], rfl⟩, by simp [put_apply]⟩⟩
  · simp only [none, ↓reduceIte]
    refine enterSlice testPart testCode 0 linked rfl (by decide) fun code ex => ?_
    by_cases full : count + 2 = cap
    · x86_steps 2 code ex room [top, frame, vecAt, stop, q2, q14, full, beq_self_eq_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, put r 13 (sp + 832#64), by simp [put_apply, frame],
        by simp [put_apply], ⟨by dsimp only [growEntry]; decide, rfl, by rw [linkSlot_eq]; rfl,
        by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, by simp [put_apply]⟩
    · x86_steps 1 code ex room [frame, vecAt, stop, q2, test, full, decide_false, Bool.not_false,
        ↓reduceIte]
      refine enterSlice roomPart roomCode 0 linked rfl (by decide) fun code ex => ?_
      x86_steps 1 code ex room [top, frame, q3]
      exact ⟨by dsimp only; decide, _, .refl, put r 13 (sp + 832#64), by simp [put_apply, frame],
        by simp [put_apply], ⟨by simp [put_apply, q14], by simp [put_apply, q3],
          fun no => no.elim⟩, by
          rw [Requested, ite_eq_right none]
          exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
            by rw [linkSlot_eq]; rfl, by same_regs [frame]⟩, by simp [put_apply]⟩⟩

/-- The registers when the new block is filled. -/
def tuckRegs (g : Nat → Word) (b : Word) (n : Nat) : Nat → Word :=
  put (put g 3 (b + word n)) 13 (word n)

/-- The code with the new block copies the contents of the vector. -/
theorem tuckGot (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp)
    (frame : g 5 = sp + 1840#64) (size : g 3 = word n) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (block : r 0 = b) (some : n ≠ 0) (short : n ≤ 520) (h0 : readLE m (sp + 832#64) 8 = a)
    (h1 : readLE m (sp + 840#64) 8 = a + word n) (from_ : UserSpan p.readable a 1)
    (into : UserSpan p.writable b 1) :
    CheckedArrives p ⟨evalEntry + 8678, r, f, m, fs⟩ (fun t =>
      if n = 1 then Reached fs sp (tuckRegs g b n) 8725 (storeLE 1 m b (readLE m a 1)) t ∧
        t.regs 1 = b
      else Calling sp fs (tuckRegs g b n) m (HeapService.move).base (evalEntry + 8722) t ∧
        t.regs 7 = b ∧ t.regs 6 = a ∧ t.regs 2 = word n) := by
  split_regs kept tuckRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice roomPart roomCode 15 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [frame, q5, q3, size, block, h0, h1, Counts.distance, sizeFew short]
  by_cases one : n = 1
  · subst one
    simp only [le_refl, decide_true, ↓reduceIte]
    refine enterSlice bytePart byteCode 0 linked rfl (by decide) fun code ex => ?_
    x86_steps 3 code ex room [show ((word 1 == 1#64) = true) by decide, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
      by same_regs [tuckRegs, q3, q5, q12, q13, q14, q15, BitVec.add_comm b], rfl⟩,
      by simp [put_apply]⟩
  · simp only [show ¬n ≤ 1 by omega, one, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code ex room [top]
    arrive_call [tuckRegs, q3, q5, q12, q13, q14, q15, block, BitVec.add_comm b]

/-- The copy of the contents returns. -/
theorem tuckBack (linked : Linked p m) (top : r 4 = sp) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (block : r 0 = b) :
    CheckedArrives p ⟨evalEntry + 8722, r, f, m, fs⟩ (fun t =>
      Reached fs sp g 8725 m t ∧ t.regs 1 = b) := by
  refine enterSlice roomPart roomCode 59 linked rfl (by decide) fun code ex => ?_
  x86_block code 62
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, by simpa [put_apply] using block⟩

end BtcLean.Impl.ISA.X86.Interpreter
