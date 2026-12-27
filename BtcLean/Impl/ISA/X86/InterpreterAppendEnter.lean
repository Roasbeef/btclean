import BtcLean.Impl.ISA.X86.InterpreterHelperPush
import BtcLean.Impl.ISA.X86.InterpreterInsertCode

/-!
  # A push onto a full stack by the push function on x86-64

  The function `vector::push_back` has its own code for a full outer block.

  Checked claims:
  * The request has room for twice the old number of elements.
  * The registers of the caller and the return address are in the frame.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core (grown)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs vec out item back guard : Word} {n : Nat}

/-- Checked instructions preserve the helpers. -/
theorem StackHelpers.trace {s t : State} (h : StackHelpers p s.mem) (path : CheckedTrace p s t) :
    StackHelpers p t.mem := fun k =>
  ⟨fun i lt => (path.frame (p.protectedCode _ ((h k).2.2 i lt).2)).trans ((h k).1 i lt), (h k).2⟩

/-- The callee-saved registers in this code. RBX is the end of the old block
and R14 is its start. R12 has the source and later the length, R13 has the
place of the new element, first as a distance, and R15 has the new block. -/
def append (out vec source place array : Word) (n : Nat) : Nat → Word
  | 3 => out + word (24 * n)
  | 5 => vec
  | 12 => source
  | 13 => place
  | 14 => out
  | _ => array

/-- The saved registers, the canary and the return address. -/
def appendSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(24#64, guard), (40#64, g 3), (48#64, g 5), (56#64, g 12), (64#64, g 13), (72#64, g 14),
    (80#64, g 15), (88#64, back)]

/-- The prologue counts the elements and requests the new block. -/
theorem appendEnter (helpers : StackHelpers p m) (room : StackRoom p 4104 112 0 sp)
    (top : r 4 = sp + 88#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 88#64) 8 = back)
    (dst : r 7 = vec) (src : r 6 = item) (access : UserSpan p.readable vec 24)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 vec 24)
    (first : readLE m vec 8 = out) (last : readLE m (vec + 8#64) 8 = out + word (24 * n))
    (stop : readLE m (vec + 16#64) 8 = out + word (24 * n)) (small : n ≤ 4000256) :
    CheckedArrives p ⟨coreAMD64StackPushBase, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs (append out vec item (word (24 * n)) (g 15) n) heap (HeapService.new).base
        (coreAMD64StackPushBase + 563) t ∧ t.regs 7 = word (24 * grown n) ∧
      Changes [insertFrame sp] m t.mem ∧
      Slots t.mem sp ((0#64, word (grown n)) :: appendSaved g guard back)) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64StackPushBase = coreAMD64StackPushBase + 0 by decide]
  have a8 : UserSpan p.readable (vec + 8#64) 8 := access.field 8 8 (by decide)
  have a16 : UserSpan p.readable (vec + 16#64) 8 := access.field 16 8 (by decide)
  have a0 : UserSpan p.readable vec 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g16 := gap.field 16 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 vec 8 := fun i lt => gap i (by omega)
  have count : (word (24 * n)).sshiftRight 3 * 12297829382473034411#64 = word n := by
    have := RV64.Eval.count 0#64 (n := n) (by omega)
    rwa [Counts.span] at this
  rw [calleeSaved_all] at kept
  x86_steps 8 linked ex room [top, dst, src, first, last, stop, beq_self_eq_true, ↓reduceIte,
    StackReads.foreign away,
    StackReads.foreignTop away, StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign g16, StackReads.foreignTop g16,
    StackReads.foreign g0, StackReads.foreignTop g0]
  have huge : (word n == 384307168202282325#64) = false := by
    have := Counts.same (n := n) (k := 384307168202282325) (by omega) (by decide)
    rw [show word 384307168202282325 = 384307168202282325#64 from rfl] at this
    rw [this]
    simp
    omega
  have ends : (out + word (24 * n) == out) = decide (n = 0) := by
    by_cases none : n = 0
    · simp [none, word]
    · have := Counts.differ out (n := 24 * n) (by omega) (by omega)
      simp [this, none]
  have old := Counts.value (n := n) (by omega)
  have one : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := by decide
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
    x86_walk linked ex room [ends, count, huge, dst, src, first, last, stop,
      StackReads.foreign g8, StackReads.foreign g16, StackReads.foreign g0,
      StackReads.foreignTop g0, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff,
      Counts.span, Counts.distance, one, beq_self_eq_true, (fits 1 (by decide) (by decide)).1,
      show word 1 = 1#64 from rfl, show (1#64 == 0#64) = false from rfl]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, append, kept]
    · exact (by decide : (1#64 + 1#64 <<< 1) <<< 3 = word (24 * grown 0))
    · change Changes (spots sp [(18446744073709551608#64, 112)]) _ _
      spot_changes
    · simp only [Slots, appendSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
        x86_norm [BitVec.add_zero, canary, kept, link, show grown 0 = 1 from rfl, word]
  · rw [decide_eq_false none] at ends
    have size : grown n = 2 * n := by unfold grown; omega
    have twice : word n + word n = word (2 * n) := by rw [Counts.add, two_mul]
    have both := fits (2 * n) (by omega) (by omega)
    have carry : decide ((word (2 * n)).toNat < (word n).toNat) = false := by
      rw [old, Counts.value (by omega)]
      simp
      omega
    x86_walk linked ex room [ends, count, huge, dst, src, first, last, stop,
      StackReads.foreign g8, StackReads.foreign g16, StackReads.foreign g0,
      StackReads.foreignTop g0, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, true_and, put_apply, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff,
      Counts.span, Counts.distance, one, beq_self_eq_true, twice, carry, both.1, both.2]
    refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, append, kept]
    · change (word (2 * n) + word (2 * n) <<< 1) <<< 3 = _
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq, size]
      omega
    · change Changes (spots sp [(18446744073709551608#64, 112)]) _ _
      spot_changes
    · simp only [Slots, appendSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
        x86_norm [BitVec.add_zero, canary, kept, link, size]

end BtcLean.Impl.ISA.X86.Interpreter
