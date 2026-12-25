import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.InterpreterCopySteps
import BtcLean.Impl.ISA.X86.InterpreterMoveSite

/-!
  # The moves of OP_2ROT on x86-64

  After the two copies OP_2ROT removes the two elements. A loop moves the
  four headers above them down by two places. The two cleared headers at the
  end then leave the stack.

  Checked claims:
  * The machine steps of the loop and of the code before and after it.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def moveRaw := isa_region coreAMD64EvalScript 21261 155
private def moveCode := moveRaw.val
private def movePart : Slice := ⟨21261, moveCode, _, by decide +kernel, moveRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out : Word} {r g : Nat → Word} {f : Flags}
  {count cap i : Nat}

/-- The registers in the loop. RBX has the header that moves next, `i` places
above the first one. -/
def twoRotRegs (r : Nat → Word) (vec out : Word) (count i : Nat) : Nat → Word :=
  put (put (put (put r 13 vec) 14 (out + word (24 * (count + 6)))) 15
    (out + word (24 * (count + 2)))) 3 (out + word (24 * (count + i + 2)))

/-- The code before the loop. -/
theorem twoRotEnter (b : Body p m sp vec out (count + 6) cap) (top : r 4 = sp) (a0 : r 0 = vec)
    (z0 : r 16 = 0#64) (z1 : r 17 = 0#64) :
    CheckedArrives p ⟨evalEntry + 21261, r, f, m, fs⟩ (fun t =>
      Reached fs sp (twoRotRegs r vec out count 0) 21275 m t ∧ t.regs 16 = 0#64 ∧
        t.regs 17 = 0#64) := by
  have r8 : UserSpan p.readable (vec + 8#64) 8 := b.readVec.field 8 8 (by decide)
  have last := b.last
  have room := b.room
  have start : out + (word (24 * (count + 6)) + 18446744073709551520#64) =
      out + word (24 * (count + 2)) := by
    rw [show 24 * (count + 6) = 24 * (count + 2) + 96 by omega, ← Counts.add, BitVec.add_assoc]
    simp [word]
  refine enterSlice movePart moveCode 0 b.linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [a0, last, start] 14
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simp [calleeSaved, put_apply, twoRotRegs], rfl⟩, by simp [put_apply, z0],
    by simp [put_apply, z1]⟩

/-- The code moves one header down by two places. -/
theorem twoRotMove : MoveCode (24 * 2) 21275 21327 21323 := by
  intro p m fs sp dst a0 b0 b1 b2 c r f linked room R W top at_ z0 z1 h0 h2 h3 h4 h5
  simp only [word, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd] at R W at_ h3 h4 h5 ⊢
  have R0 : UserSpan p.readable dst 8 := by simpa using R.field 0 8 (by decide)
  have R2 : UserSpan p.readable (dst + 16#64) 8 := R.field 16 8 (by decide)
  have R3 : UserSpan p.readable (dst + 48#64) 16 := R.field 48 16 (by decide)
  have R5 : UserSpan p.readable (dst + 64#64) 8 := R.field 64 8 (by decide)
  have W0 : UserSpan p.writable dst 16 := by simpa using W.field 0 16 (by decide)
  have W2 : UserSpan p.writable (dst + 16#64) 8 := W.field 16 8 (by decide)
  have W3 : UserSpan p.writable (dst + 48#64) 16 := W.field 48 16 (by decide)
  have W5 : UserSpan p.writable (dst + 64#64) 8 := W.field 64 8 (by decide)
  refine enterSlice movePart moveCode 14 linked rfl (by decide) fun code ex => ?_
  x86_steps 4 code ex room [at_, z0, z1, h0, h2, h3, h4, h5]
  generalize heapEq : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
    (dst + 48#64) 0#64) (dst + 56#64) 0#64) (dst + 64#64) 0#64) (dst + 16#64) b2) dst b0)
    (dst + 8#64) b1 = heap at *
  have built : Changes ((dst, 24) :: (dst + 48#64, 24) :: spots sp []) m heap := by
    rw [← heapEq]
    repeat first
      | with_reducible exact Changes.refl
      | with_reducible refine objectStore ?_ _ (by decide)
      | with_reducible refine objectStoreFirst ?_ (by decide)
      | with_reducible refine secondStore ?_ _ (by decide)
  have fields : (readLE heap dst 8 = b0 ∧ readLE heap (dst + 8#64) 8 = b1 ∧
      readLE heap (dst + 16#64) 8 = b2) ∧ readLE heap (dst + 48#64) 8 = 0#64 ∧
      readLE heap (dst + 56#64) 8 = 0#64 ∧ readLE heap (dst + 64#64) 8 = 0#64 := by
    rw [← heapEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> x86_norm [BitVec.add_zero]
  by_cases none : a0 = 0#64
  · subst none
    x86_steps 1 code ex room [beq_self_eq_true, ↓reduceIte]
    refine ⟨by dsimp only; decide, _, .refl, _, built, fields.1, fields.2, ?_⟩
    exact ⟨⟨by dsimp only; decide, rfl, top, by simp [calleeSaved, put_apply], rfl⟩,
      by simp [put_apply, z0], by simp [put_apply, z1]⟩
  · have some' : (a0 == 0#64) = false := by simpa using none
    x86_steps 2 code ex room [some', Bool.false_eq_true, ↓reduceIte, top, spanBack]
    refine ⟨by dsimp only; decide, _, .refl, _, built, fields.1, fields.2, ?_⟩
    rw [ite_eq_right none]
    exact ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl,
      by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl, rfl⟩

/-- The code after the release. -/
theorem twoRotBack : MoveBack 21323 21327 := by
  intro p m fs sp r g f linked top kept
  refine enterSlice movePart moveCode 62 linked rfl (by decide) fun code ex => ?_
  x86_block code 66
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top,
    by simpa [calleeSaved, put_apply] using kept, rfl⟩, by simp [put_apply], by simp [put_apply]⟩

/-- The loop goes on to the next header. -/
theorem twoRotNext (b : Body p m sp vec out (count + 6) cap) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = twoRotRegs g vec out count i j) (more : i < 3)
    (z0 : r 16 = 0#64) (z1 : r 17 = 0#64) :
    CheckedArrives p ⟨evalEntry + 21327, r, f, m, fs⟩ (fun t =>
      Reached fs sp (twoRotRegs g vec out count (i + 1)) 21275 m t ∧ t.regs 16 = 0#64 ∧
        t.regs 17 = 0#64) := by
  have fits := b.fits
  have small := b.small
  have room := b.room
  have q3 := kept 3 (by decide)
  have q14 := kept 14 (by decide)
  have next := end_of (k := 1) (head := out + word (24 * (count + i + 2))) rfl
  have test := (placeFull (out := out) (count := count + (i + 1) + 2) (cap := count + 6) (by omega)
    (by omega)).2
  simp only [twoRotRegs, put_apply, Nat.reduceEqDiff, ↓reduceIte] at q3 q14
  rw [show count + i + 2 + 1 = count + (i + 1) + 2 by omega, show word (24 * 1) = 24#64 from rfl]
    at next
  refine enterSlice movePart moveCode 66 b.linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [q3, q14, ← next, test, show ¬count + (i + 1) + 2 = count + 6 by omega,
    decide_false, Bool.not_false, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl, top, fun j own => ?_, rfl⟩,
    by simp [put_apply, z0], by simp [put_apply, z1]⟩
  by_cases three : j = 3
  · subst three
    simp [put_apply, twoRotRegs]
  · have := kept j own
    simpa [put_apply, twoRotRegs, three] using this

/-- After the last header the end of the stack moves back by two places. -/
theorem twoRotLeave (b : Body p m sp vec out (count + 6) cap) (top : r 4 = sp)
    (frame : r 5 = sp + 1840#64)
    (kept : ∀ j ∈ calleeSaved, r j = twoRotRegs g vec out count 3 j)
    (h0 : readLE m (out + word (24 * (count + 4))) 8 = 0#64)
    (h1 : readLE m (out + word (24 * (count + 5))) 8 = 0#64) :
    CheckedArrives p ⟨evalEntry + 21327, r, f, m, fs⟩ (fun t =>
      t.pc = evalEntry + 21416 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12 ∧ t.regs 14 = out + word (24 * (count + 4)) ∧
      t.mem = storeLE 8 m (vec + 8#64) (out + word (24 * (count + 4)))) := by
  have fits := b.fits
  have small := b.small
  have q3 := kept 3 (by decide)
  have q13 := kept 13 (by decide)
  have q14 := kept 14 (by decide)
  have q15 := kept 15 (by decide)
  simp only [twoRotRegs, put_apply, Nat.reduceEqDiff, ↓reduceIte] at q3 q13 q14 q15
  have place (j : Nat) : out + word (24 * (count + j)) = out + word (24 * count) + word (24 * j) :=
    end_of rfl
  have R := b.read count 6 (by decide) fits
  have R4 : UserSpan p.readable (out + word (24 * count) + 96#64) 8 := R.field 96 8 (by decide)
  have R5 : UserSpan p.readable (out + word (24 * count) + 120#64) 8 := R.field 120 8 (by decide)
  have r8 : UserSpan p.readable (vec + 8#64) 8 := b.readVec.field 8 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := b.writeVec.field 8 8 (by decide)
  obtain ⟨linked, room, vecAt, -, -, away, first, last, -, -, -, -, -, -, -⟩ := b
  simp only [show count + 3 + 2 = count + 5 by omega, place, word, Nat.reduceMul]
    at q3 q14 q15 last h0 h1 ⊢
  generalize out + BitVec.ofNat 64 (24 * count) = head at *
  have back : head + (144#64 + -(head + 48#64)) = 96#64 := by
    rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    bv_omega
  have ne4 : (head + 144#64 == head + 96#64) = false := by simp
  have ne5 : (head + 144#64 == head + 120#64) = false := by simp
  refine enterSlice movePart moveCode 66 linked rfl (by decide) fun code ex => ?_
  x86_steps 9 code ex room [q3, q13, q14, q15, frame, vecAt, store_same vecAt, last, back, h0, h1,
    ne4, ne5, beq_self_eq_true, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, top,
    by simp [put_apply, frame], by simp [put_apply], by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
