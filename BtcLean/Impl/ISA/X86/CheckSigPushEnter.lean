import BtcLean.Impl.ISA.X86.CheckSigOperand
import BtcLean.Impl.ISA.X86.Calling
import BtcLean.Impl.ISA.X86.CheckSigInsertEnter

/-!
  # The entry of the signature push on x86-64

  Core serializes the signature as a script push before it searches the
  script code for it. The first block chooses the opcode from the size.
  The target object has only inline bytes.

  Checked claims:
  * Up to 75 bytes the size itself is the opcode.
  * Up to 255 bytes the opcode is 0x4c, and up to 65,535 bytes 0x4d.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The linked address of CScript << vector. -/
abbrev push : Word := coreAMD64BuildSignatureScriptBase

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs obj vec ptr back guard : Word} {k n : Nat}

/-- The words that the epilogue reads. -/
def pushSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(8, guard), (24, g 3), (32, g 5), (40, g 12), (48, g 13), (56, g 14), (64, g 15), (72, back)]

/-- The state at the first insertion. The byte `op` waits at `off`, and the
script has `k` bytes. -/
structure PushFirst (m : Memory) (g : Nat → Word) (sp fs guard back obj vec : Word)
    (k : Nat) (off : Word) (op : BitVec 8) (site : Word) (t : State) (heap : Memory) : Prop where
  /-- The call. -/
  call : Calling sp fs t.regs heap insert site t
  /-- RBX: the target object. -/
  target : t.regs 3 = obj
  /-- RBP: the signature. -/
  sig : t.regs 5 = vec
  /-- RDI: the object. -/
  dst : t.regs 7 = obj
  /-- RSI: the end of the script. -/
  place : t.regs 6 = obj + word k
  /-- RDX: the opcode's address. -/
  src : t.regs 2 = sp + off
  /-- The opcode. -/
  byte : heap (sp + off) = op
  /-- The written slots. -/
  keep : Changes (spots sp [(3, 4), (8, 8), (24, 48)]) m heap
  /-- The saved words. -/
  saved : Slots heap sp (pushSaved g guard back)

/-- The size decides between three opcodes. -/
theorem pushEnter (code : Linked p m) (room : StackRoom p 4224 80 0 sp)
    (top : r 4 = sp + 72#64) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 4224) 4304 (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (link : readLE m (sp + 72#64) 8 = back)
    (dst : r 7 = obj) (sig : r 6 = vec) (access : UserSpan p.readable (obj + 28#64) 4)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4224) 4304 (obj + 28#64) 4)
    (field : readLE m (obj + 28#64) 4 = word k) (head : UserSpan p.readable vec 16)
    (gapv : DisjointRead (sp - BitVec.ofNat 64 4224) 4304 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word n)
    (short : k < 28) (small : n ≤ 65535) :
    CheckedArrives p ⟨push + 0, r, f, m, fs⟩ (fun t => ∃ heap,
      n ≤ 75 ∧ PushFirst m g sp fs guard back obj vec k 3 (.ofNat 8 n) (push + 90) t heap ∨
      75 < n ∧ n ≤ 255 ∧ PushFirst m g sp fs guard back obj vec k 4 76 (push + 317) t heap ∨
      255 < n ∧ PushFirst m g sp fs guard back obj vec k 6 77 (push + 429) t heap) := by
  have ex := (code .push).2
  replace code := (code .push).1
  simp only [Code.base, Code.image] at code ex
  have v0 : UserSpan p.readable vec 8 := head.head 8 (by decide)
  have v8 : UserSpan p.readable (vec + 8#64) 8 := head.at_ 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4224) 4304 vec 8 := fun i lt => gapv i (by omega)
  have g8 := gapv.field 8 8 (by decide)
  rw [calleeSaved_all] at kept
  have direct := Counts.upTo (n := n) (k := 75) (by omega) (by decide)
  have one := Counts.upTo (n := n) (k := 255) (by omega) (by decide)
  have two := Counts.upTo (n := n) (k := 65535) (by omega) (by decide)
  have value := Counts.value (n := n) (by omega)
  have low0 := Counts.low (n := k) (by omega)
  have none : (decide ((word k).toNat < (BitVec.zeroExtend 64
      (BitVec.truncate 32 (28#64 : Word))).toNat) ||
      word k == BitVec.zeroExtend 64 (BitVec.truncate 32 (28#64 : Word))) = true := by
    rw [Counts.low28, Counts.value (by omega), show (28#64 : Word).toNat = 28 from rfl]
    simp [short]
  x86_steps 8 code ex room [top, dst, sig, field, first, last, Counts.distance, value, direct,
    StackReads.foreign away, StackReads.foreignTop away, StackReads.foreign g0,
    StackReads.foreignTop g0, StackReads.foreign g8, StackReads.foreignTop g8,
    StackReads.foreign gap, StackReads.foreignTop gap, canary]
  by_cases h75 : n ≤ 75
  · simp only [h75, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    x86_steps 2 code ex room [low0, none, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    x86_steps 1 code ex room [low0]
    refine ⟨by dsimp only; decide, _, .refl, _, .inl ⟨⟨?_, rfl, by rw [linkSlot_eq], ?_,
      fun _ _ => rfl⟩, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩⟩
    · dsimp only; decide
    · rw [linkSlot_eq]; rfl
    · simp [put_apply, dst]
    · simp [put_apply, dst]
    · simp [storeLE, word]
    · spot_changes
    · simp only [Slots, pushSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]
  · simp only [h75, decide_false, Bool.not_false, ↓reduceIte]
    x86_steps 1 code ex room [value, one]
    by_cases h255 : n ≤ 255
    · simp only [h255, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      x86_steps 2 code ex room [low0, none, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      x86_steps 1 code ex room [low0]
      refine ⟨by dsimp only; decide, _, .refl, _, .inr (.inl ⟨by omega, ⟨?_, rfl,
        by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩)⟩
      · dsimp only; decide
      · rw [linkSlot_eq]; rfl
      · simp [put_apply, dst]
      · simp [put_apply, dst]
      · simp [storeLE]
      · spot_changes
      · simp only [Slots, pushSaved, List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]
    · simp only [h255, decide_false, Bool.not_false, ↓reduceIte]
      x86_steps 1 code ex room [value, two, small, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      x86_steps 2 code ex room [low0, none, decide_true, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      x86_steps 1 code ex room [low0]
      refine ⟨by dsimp only; decide, _, .refl, _, .inr (.inr ⟨by omega, ⟨?_, rfl,
        by rw [linkSlot_eq], ?_, fun _ _ => rfl⟩, rfl, rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩)⟩
      · dsimp only; decide
      · rw [linkSlot_eq]; rfl
      · simp [put_apply, dst]
      · simp [put_apply, dst]
      · simp [storeLE]
      · spot_changes
      · simp only [Slots, pushSaved, List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;> x86_norm [canary, kept, link]

end BtcLean.Impl.ISA.X86.CheckSig
