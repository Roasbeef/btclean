import BtcLean.Impl.ISA.X86.CheckSigPushEnter

/-!
  # The length bytes of the signature push on x86-64

  After the opcodes 0x4c and 0x4d Core appends the size in one or two
  bytes. One byte goes through the same insertion as the opcode. Two
  bytes are stored directly, because the script has only one byte yet.

  Checked claims:
  * The second insertion passes the low byte of the size.
  * The direct store raises the length by two.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs obj vec ptr : Word} {n : Nat}

/-- One length byte is inserted at the end. -/
theorem pushLength (code : Linked p m) (room : StackRoom p 4224 80 0 sp) (top : r 4 = sp)
    (dst : r 3 = obj) (sig : r 5 = vec) (access : UserSpan p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4224) 4304 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word 1) (head : UserSpan p.readable vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n) :
    CheckedArrives p ⟨push + 317, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs t.regs heap insert (push + 363) t ∧ t.regs 3 = obj ∧ t.regs 5 = vec ∧
      t.regs 7 = obj ∧ t.regs 6 = obj + word 1 ∧ t.regs 2 = sp + 5#64 ∧
      heap (sp + 5#64) = .ofNat 8 n ∧ Changes (spots sp [(5, 1)]) m heap) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 : UserSpan p.readable vec 8 := head.head 8 (by decide)
  have v8 : UserSpan p.readable (vec + 8#64) 8 := head.at_ 8 8 (by decide)
  rw [show word 1 = 1#64 from rfl] at *
  have low1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have none : (decide (BitVec.toNat 1#64 < (28#64).toNat) || (1#64 : Word) == 28#64) = true := by
    decide
  x86_walk code ex room [top, dst, sig, first, last, Counts.distance, field, low1, none,
    Counts.low28, StackReads.foreign gap, StackReads.foreignTop gap, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply, dst]
  · simp [put_apply, sig]
  · simp [put_apply]
  · simp [put_apply]
  · simp [storeLE, word]
  · spot_changes

/-- Two length bytes have room behind the opcode. -/
theorem pushWide (code : Linked p m) (room : StackRoom p 4224 80 0 sp) (top : r 4 = sp)
    (dst : r 3 = obj) (sig : r 5 = vec) (access : UserSpan p.readable (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word 1) (head : UserSpan p.readable vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n) :
    CheckedArrives p ⟨push + 429, r, f, m, fs⟩ (fun t =>
      Calling sp fs t.regs m (HeapService.move).base (push + 677) t ∧ t.regs 3 = obj ∧
      t.regs 5 = vec ∧ t.regs 12 = obj + word 1 ∧ t.regs 13 = word n ∧ t.regs 2 = 0) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 : UserSpan p.readable vec 8 := head.head 8 (by decide)
  have v8 : UserSpan p.readable (vec + 8#64) 8 := head.at_ 8 8 (by decide)
  rw [show word 1 = 1#64 from rfl] at *
  have low1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have low3 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 := by decide
  have none : (decide (BitVec.toNat 1#64 < (28#64).toNat) || (1#64 : Word) == 28#64) = true := by
    decide
  have fits : (decide (BitVec.toNat 3#64 < (28#64).toNat) || (3#64 : Word) == 28#64) = true := by
    decide
  x86_walk code ex room [top, dst, sig, first, last, Counts.distance, field, low1, low3, none, fits,
    Counts.low28,    ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, by rw [linkSlot_eq], ?_,
    fun _ _ => rfl⟩, ?_, ?_, ?_, rfl, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [put_apply, dst]
  · simp [put_apply, sig]
  · simp [put_apply, BitVec.add_comm]
  · simp [put_apply]

/-- The size and both bytes are stored. -/
theorem pushWideStore (code : Linked p m) (dst : r 3 = obj) (place : r 12 = obj + word 1)
    (count : r 13 = word n) (read : UserSpan p.readable obj 32)
    (write : UserSpan p.writable obj 32) (field : readLE m (obj + 28#64) 4 = word 1) :
    CheckedArrives p ⟨push + 677, r, f, m, fs⟩ (fun t => t.pc = push + 90 ∧ t.fsBase = fs ∧
      t.mem = storeLE 2 (storeLE 4 m (obj + 28#64) 3#64) (obj + 1#64) (word n) ∧ t.regs = r) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  rw [show word 1 = 1#64 from rfl] at *
  have low1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have low3 : BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 := by decide
  x86_block code
  x86_norm [dst, field, low1, low3]
  refine ⟨⟨read.at_ 28 4 (by decide), write.at_ 28 4 (by decide)⟩, ?_⟩
  replace code := code.afterStore 4 3#64 ((write.at_ 28#64 4 (by decide)).apart ex)
  x86_block code
  x86_norm [place, count]
  refine ⟨write.at_ 1 2 (by decide), ?_⟩
  replace code := code.afterStore 2 (word n) ((write.at_ 1#64 2 (by decide)).apart ex)
  x86_block code 90
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- After the second insertion the code joins the common path. -/
theorem pushJoin (code : Linked p m) :
    CheckedArrives p ⟨push + 363, r, f, m, fs⟩ (fun t => t = ⟨push + 90, r, f, m, fs⟩) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  x86_block code 90
  exact ⟨by dsimp only; decide, _, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.CheckSig
