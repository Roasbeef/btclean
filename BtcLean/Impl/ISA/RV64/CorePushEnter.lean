import BtcLean.Impl.ISA.RV64.CoreInsertReady
import BtcLean.Impl.ISA.RV64.CoreOperand

/-!
  # The entry of the signature push on RV64

  Core serializes the signature as a script push before it searches the
  script code for it. The first block chooses the opcode from the size.
  The target object is empty.

  Checked claims:
  * Up to 75 bytes the size itself is the opcode.
  * Up to 255 bytes the opcode is 0x4c, and up to 65,535 bytes 0x4d.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.value Counts.distance StackReads.foreign)

set_option maxRecDepth 65536

/-- The linked address of CScript << vector. -/
abbrev push : Word := coreRV64BuildSignatureScriptBase

/-- The table entry of the stack guard, relative to the function. -/
theorem pushGuard : coreRV64BuildSignatureScriptBase + 9643156#64 = guardSlot := by decide

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell obj vec ptr back guard : Word} {k n : Nat}

/-- The words that the epilogue reads. -/
def pushSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(40, guard), (56, g 23), (64, g 22), (72, g 21), (80, g 20), (88, g 19), (96, g 18),
    (104, g 9), (112, g 8), (120, back)]

/-- The callee-saved registers before the copy: the signature, the object and
the address of the guard. -/
def pushLive (g : Nat → Word) (vec obj cell : Word) : Nat → Word
  | 8 => vec
  | 18 => obj
  | 21 => cell
  | j => g j

/-- The state at the first insertion. The byte `op` waits at `off`, and the
script has `k` bytes. -/
structure PushFirst (m : Memory) (g : Nat → Word) (sp cell guard back obj vec : Word)
    (k : Nat) (off : Word) (op : BitVec 8) (site : Word) (t : State) (heap : Memory) : Prop where
  /-- The call. -/
  call : Calling sp (pushLive g vec obj cell) heap insert site t
  /-- A0: the object. -/
  dst : t.regs 10 = obj
  /-- A1: the end of the script. -/
  place : t.regs 11 = obj + word k
  /-- A2: the opcode's address. -/
  src : t.regs 12 = sp + off
  /-- The opcode. -/
  byte : heap (sp + off) = op
  /-- The written slots. -/
  keep : Changes (spots sp [(27, 4), (40, 8), (56, 72)]) m heap
  /-- The saved words. -/
  saved : Slots heap sp (pushSaved g guard back)

/-- The size decides between three opcodes. -/
theorem pushEnter (code : Linked p m) (room : Room p 4224 128 0 sp)
    (top : r 2 = sp + 128#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4224) 4352 cell guard)
    (dst : r 10 = obj) (sig : r 11 = vec) (access : DataAccess p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4224) 4352 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word k) (head : Span p.readable vec 16)
    (align : vec.toNat % 8 = 0)
    (gapv : DisjointRead (sp - BitVec.ofNat 64 4224) 4352 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n)
    (short : k < 28) (small : n ≤ 65535) :
    CheckedArrives p ⟨push + 0, r, m⟩ (fun t => ∃ heap,
      n ≤ 75 ∧ PushFirst m g sp cell guard back obj vec k 27 (.ofNat 8 n) (push + 82) t heap ∨
      75 < n ∧ n ≤ 255 ∧
        PushFirst m g sp cell guard back obj vec k 28 76 (push + 250) t heap ∨
      255 < n ∧ PushFirst m g sp cell guard back obj vec k 30 77 (push + 380) t heap) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 := first_access head align 8 (by decide) (by decide)
  have v8 := field_access head align 8#64 8 (by decide) (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4224) 4352 vec 8 := fun i lt => gapv i (by omega)
  have g8 := gapv.field 8 8 (by decide)
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  have value := Counts.value (n := n) (by omega)
  have signed : ((word k).truncate 32).signExtend 64 = word k := X86.Counts.signed (by omega)
  have inline : decide ((word k).toNat ≤ 28) = true := by
    rw [Counts.value (by omega)]
    simpa using short.le
  have outside : decide (28 < (word k).toNat) = false := by
    rw [Counts.value (by omega)]
    simpa using short.le
  rv_steps 11 code ex room [top, pushGuard, dst, sig, field, first, last, Counts.distance, value,
    seen.slot, seen.value, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
    StackReads.foreign g0, StackReads.foreign g8, StackReads.foreign gap]
  by_cases h75 : 75 < n
  · simp only [h75, decide_true, ↓reduceIte]
    rv_steps 1 code ex room [value]
    by_cases h255 : 255 < n
    · simp only [h255, decide_true, ↓reduceIte]
      rv_steps 1 code ex room [value, Nat.not_le.mpr (by omega : n < 65536)]
      rv_walk code ex room [dst, signed, outside, Bool.false_eq_true, ↓reduceIte,
        shifts (n := k) (by omega)]
      refine ⟨_, .refl, _, .inr (.inr ⟨⟨?_, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩)⟩
      · dsimp only; decide
      · simp [saved, put_apply, pushLive, kept]
      · simp [storeLE]
      · rv_spots
      · simp only [Slots, pushSaved, List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]
    · simp only [h255, decide_false, Bool.false_eq_true, ↓reduceIte]
      rv_walk code ex room [dst, signed, inline, ↓reduceIte, shifts (n := k) (by omega)]
      refine ⟨_, .refl, _, .inr (.inl ⟨by omega, ⟨?_, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_,
        ?_, ?_⟩)⟩
      · dsimp only; decide
      · simp [saved, put_apply, pushLive, kept]
      · simp [storeLE]
      · rv_spots
      · simp only [Slots, pushSaved, List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]
  · simp only [h75, decide_false, Bool.false_eq_true, ↓reduceIte]
    rv_walk code ex room [dst, signed, inline, ↓reduceIte, shifts (n := k) (by omega)]
    refine ⟨_, .refl, _, .inl ⟨by omega, ⟨?_, rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩⟩
    · dsimp only; decide
    · simp [saved, put_apply, pushLive, kept]
    · simp [storeLE, word]
    · rv_spots
    · simp only [Slots, pushSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> rv_norm [kept, link]

end BtcLean.Impl.ISA.RV64.CoreSpend
