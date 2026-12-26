import BtcLean.Impl.ISA.X86.InterpreterInsertCode

/-!
  # Growing the script stack in the middle on x86-64

  OP_TUCK inserts below the last two elements. When the outer block is full,
  it calls the same function as a push, but with another place.

  Checked claims:
  * The request has room for twice the old number of elements.
  * The distance from the start to the place is kept in a register.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs vec out item back guard slot array : Word} {i n : Nat}

/-- The callee-saved registers after the first request. RBX is the place in
the old block and RBP is its end. R14 is the place of the new element, first
as a distance, and R15 is the new block. -/
def middle (out vec slot array : Word) (i n : Nat) : Nat → Word
  | 3 => out + word (24 * i)
  | 5 => out + word (24 * n)
  | 12 => out
  | 13 => vec
  | 14 => slot
  | _ => array

/-- The spilled words during the first request. -/
def middleSaved (g : Nat → Word) (guard back item : Word) (n : Nat) : List (Word × Word) :=
  (8#64, item) :: (16#64, word (grown n)) :: growSaved g guard back

/-- The prologue counts the elements and requests the new block. -/
theorem middleEnter (linked : Linked p m) (room : StackRoom p 4104 112 0 sp)
    (top : r 4 = sp + 104#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 104#64) 8 = back)
    (dst : r 7 = vec) (pos : r 6 = out + word (24 * i)) (src : r 2 = item)
    (access : UserSpan p.readable vec 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 vec 16)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * n))
    (small : n ≤ 4000256) :
    CheckedArrives p ⟨growEntry + 0, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (middle out vec (word (24 * i)) (g 15) i n) heap (HeapService.new).base
        (growEntry + 540) t ∧ t.regs 7 = word (24 * grown n) ∧
      Changes [insertFrame sp] m t.mem ∧ Slots t.mem sp (middleSaved g guard back item n)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have a8 : UserSpan p.readable (vec + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vec 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 vec 8 := fun i lt => gap i (by omega)
  have count : (out + (word (24 * n) + -out)).sshiftRight 3 * 12297829382473034411#64 = word n := by
    have := RV64.Eval.count out (n := n) (by omega)
    rwa [BitVec.sub_eq_add_neg, BitVec.add_assoc] at this
  rw [calleeSaved_all] at kept
  x86_walk linked ex room [top, dst, pos, src, first, last, count, StackReads.foreign away,
    StackReads.foreignTop away, StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign g0, StackReads.foreignTop g0] 89
  have huge : (word n == 384307168202282325#64) = false := by
    have := Counts.same (n := n) (k := 384307168202282325) (by omega) (by decide)
    rw [show word 384307168202282325 = 384307168202282325#64 from rfl] at this
    rw [this]
    simp
    omega
  rw [huge]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have ends : (out == out + word (24 * n)) = decide (n = 0) := by
    by_cases none : n = 0
    · simp [none, word]
    · have := Counts.differ out (n := 24 * n) (by omega) (by omega)
      rw [Bool.beq_comm] at this
      simp [this, none]
  have old := Counts.value (n := n) (by omega)
  have one : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
  have low (x : Word) : BitVec.zeroExtend 64 (BitVec.truncate (8 * 1) (x &&& ~~~255#64 ||| 0#64)) =
      0#64 := by
    bv_decide
  have fits : ∀ k ≤ 8000512, 0 < k → (decide ((word k).toNat < (384307168202282325#64).toNat) ||
      word k == 384307168202282325#64) = true ∧ (word k == 0#64) = false := by
    intro k le pos
    have v := Counts.value (n := k) (by omega)
    constructor
    · rw [v, decide_eq_true (by simp; omega), Bool.true_or]
    · have := Counts.same (n := k) (k := 0) (by omega) (by decide)
      rw [show word 0 = 0#64 from rfl] at this
      rw [this]
      simp
      omega
  by_cases none : n = 0
  · subst none
    rw [decide_eq_true rfl] at ends
    x86_walk linked ex room [ends, top, src, pos, dst, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff,
      Counts.span, Counts.distance, one, low, beq_self_eq_true, (fits 1 (by decide) (by decide)).1,
      show word 1 = 1#64 from rfl, show (1#64 == 0#64) = false from rfl]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, middle, kept]
    · exact (by decide : (1#64 + 1#64 <<< 1) <<< 3 = word (24 * grown 0))
    · change Changes (spots sp [(18446744073709551608#64, 112)]) _ _
      spot_changes
    · simp only [Slots, middleSaved, growSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
        x86_norm [canary, kept, link, src, show grown 0 = 1 from rfl, word]
  · rw [decide_eq_false none] at ends
    have size : grown n = 2 * n := by unfold grown; omega
    have twice : word n + word n = word (2 * n) := by rw [Counts.add, two_mul]
    have both := fits (2 * n) (by omega) (by omega)
    have carry : decide ((word (2 * n)).toNat < (word n).toNat) = false := by
      rw [old, Counts.value (by omega)]
      simp
      omega
    x86_walk linked ex room [ends, top, src, pos, dst, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff,
      Counts.span, Counts.distance, one, low, beq_self_eq_true, twice, carry, both.1, both.2]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, middle, kept]
    · change (word (2 * n) + word (2 * n) <<< 1) <<< 3 = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, size]
      omega
    · change Changes (spots sp [(18446744073709551608#64, 112)]) _ _
      spot_changes
    · simp only [Slots, middleSaved, growSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
        x86_norm [canary, kept, link, src, size]

end BtcLean.Impl.ISA.X86.Interpreter
