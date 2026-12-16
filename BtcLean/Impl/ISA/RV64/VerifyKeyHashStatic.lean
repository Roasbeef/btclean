import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushCommitment

/-!
  # Static memory across the RV64 Core commitment push

  Prove preservation once for the entire immutable region. Each
  subsequent reader can recover code, data and the script header
  without replaying all earlier allocations for each field.

  Checked claims:
  * Every checked trace preserves the static region.
  * The reached fourth push leaves all static bytes at their initial values.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)

open Tokenizer (Keeps)

/-- The script, checker and read-only images lie outside
the unlocking page, result word, caller frames and allocator. -/
def staticByte (p : Word) : Prop :=
  0x3000 ≤ p.toNat ∧ p.toNat < 0x4000000 ∧
    (p.toNat < 0x4000 ∨ (0x4800 ≤ p.toNat ∧ p.toNat < 0x4900) ∨ 0x8000 ≤ p.toNat)

/-- Every byte in a nonwrapping interval wholly inside the static
part of the fixture belongs to the protected set. -/
theorem staticSpan {p : Word} {n : Nat}
    (loc : 0x3000 ≤ p.toNat ∧ p.toNat + n ≤ 0x1000000 ∧
      (p.toNat + n ≤ 0x4000 ∨ 0x8000 ≤ p.toNat)) : Span staticByte p n := by
  apply EngineWitness.interval (by omega)
  intro x lo hi
  unfold staticByte
  omega

/-- A checked instruction path cannot modify a static byte. -/
theorem checkedStatic (path : CheckedTrace permissions s t) :
    Keeps staticByte s.mem t.mem := by
  intro p loc
  apply path.frame
  unfold staticByte at loc
  simp only [permissions]
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The common initial image supplies the locking prevector, code,
static tables and guard cell at every subsequent opcode. -/
def ImageAt (hash : List UInt8) (heap : Memory) : Prop :=
  Keeps staticByte (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172]))) heap

/-- A checked instruction sequence preserves the caller's image. -/
theorem ImageAt.trace (before : ImageAt hash s.mem)
    (path : CheckedTrace permissions s t) : ImageAt hash t.mem :=
  fun p hp => (checkedStatic path p hp).trans (before p hp)

/-- The reader writes its private slots and temporary vector.
The spare push writes the payload and end pointer. All bytes in
the caller's static image keep their original values. -/
theorem PushedCommitment.image
    (run : PushedCommitment hash signature key ptr address array fresh out z)
    (origin : FromHandler sig hash signature key ptr address array fresh out) :
    ImageAt hash z.mem := by
  obtain ⟨u, read, placed⟩ := run.1
  obtain ⟨t, w, stack, cont, _, literal⟩ := read.1
  obtain ⟨_, _, mem, _, _, _, dst, _, regs, _⟩ := cont
  have head := (literal.registers regs).1.2.2.2.1.trans dst
  have keep := literal.2.2.2.1
  rw [regs.1.1] at keep
  have result := placed.2.2.2.2
  intro p loc
  unfold staticByte at loc
  have span : Span live p 1 := VerifySequenceFixture.keptRegion (by omega)
  have gap {q : Word} {k : Nat} (h : 0x4000 ≤ q.toNat ∧ q.toNat + k ≤ 0x4800 ∨
      0x4900 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000) :
      DisjointRead q k p 1 := away (by omega)
  have same := result.kept p 1 (duringSpan (retainedSpan span) (gap (by decide)))
    (by rw [head]; exact gap (by decide))
  have old := Kept.external keep (protectSpan span) (gap (by decide)) (gap (by decide))
  rw [mem] at old
  have eq := same.trans (old.trans (stack.readOnly origin (by omega)))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
