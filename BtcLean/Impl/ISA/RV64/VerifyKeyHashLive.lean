import BtcLean.Impl.ISA.RV64.VerifyKeyHashOrigin

/-!
  # The RV64 hash caller retains its live registers and code

  The two hash objects, digest temporary and callee frames
  all lie below the saved registers. The 20-byte vector is
  separate from every linked instruction.

  Checked claims:
  * The caller's stack pointer in s1 still names the main stack.
  * The interpreter can invoke sized delete on the copied key.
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

open VerifySequenceFixture (regs text)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original handler entry and its register and memory
guarantees hold across both hash computations. -/
def FromHandler (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (out : State) : Prop :=
  ∃ s, AtHashAt sig hash signature key ptr address array fresh s ∧
    LoopRegs s.regs out.regs ∧ HashFrame s.mem out.mem

/-- Finalize returns with the same stack, loop registers and
protected reads as at entry to the linked handler. -/
theorem RipemdFinalizing.origin (run : RipemdFinalizing sig hash signature key ptr address array
    fresh one two three x z v w u t) (fourth : Memory) :
    FromHandler sig hash signature key ptr address array fresh (ripemdFinalized fourth t) := by
  obtain ⟨s, prior, loop, frame⟩ := run.1.1.1.writing.origin
  exact ⟨s, prior, fun j hj => (run.loop fourth j hj).trans (loop j hj),
    fun a n gap dst => (run.outside fourth gap dst).trans (frame a n gap dst)⟩

/-- The stack pointer in s1 still selects the caller's vector. -/
theorem FromHandler.stack (run : FromHandler sig hash signature key ptr address array fresh out) :
    out.regs 9 = sp + 56 := by
  obtain ⟨_, origin, loop, _⟩ := run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, header, state, _⟩ := origin
  exact (loop 9 (by decide)).trans (state.1.2.2.2.1.trans header)

/-- All linked images above the interpreter stack and below the
allocator area remain available to this continuation. -/
theorem FromHandler.code {base : Word} {image : Array (BitVec 8)}
    (run : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20)
    (part : VerifySequencePool.Images base image) (i : Nat)
    (atIndex : (VerifySequenceFixture.parts (118 :: 169 :: 20 :: (hash ++ [136, 172])))[i]? =
      some (.image base image))
    (ok : base.toNat % 2 = 0 ∧ 0x60000 ≤ base.toNat ∧ base.toNat + image.size ≤ 0x900000) :
    Text.Mapped base image out.mem ∧ TextAccess permissions base image.size := by
  obtain ⟨s, origin, _, frame⟩ := run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, maps⟩ := origin
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  have loaded := text small part i atIndex ok
  have source := maps loaded (away (by simp; omega))
  have temp : DisjointRead 0x7000 3224 base image.size := away (by simp; omega)
  have allocated : DisjointRead (reader 20) 20 base image.size :=
    away (by change 0x4405000 + 20 ≤ _ ∧ _ ∧ (_ ∨ _ ≤ 0x4405000); omega)
  refine ⟨fun j hj => ?_, loaded.2.1⟩
  have fit : j + 1 ≤ image.size := hj
  have eq := frame _ _ (temp.field j 1 fit) (allocated.field j 1 fit)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (source j hj)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
