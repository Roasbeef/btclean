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

/-- The two starts differ in the verifier's saved stack, but use
the same growth sites and carry the same protected external reads.
The checked path through DUP and the hash frame share the same state. -/
def HandlerHistory (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (out : State) : Prop :=
  ∃ s, DigestInput hash signature key ptr address array fresh s ∧
    LoopRegs s.regs out.regs ∧ HashFrame s.mem out.mem ∧
    (signature.length ≤ 520 → key.length ≤ 520 →
      Core.SequencePool.Earlier live [(ptr, signature), (address, key)]) ∧
    ∃ (u v w : State) (old : Word) (keep : Word → Prop), (∀ x, live x → keep x) ∧
      (∀ a n, Verify.Protected live sp VerifyWitness.low (regs 15) a n →
        readLE u.mem a n = readLE (memory sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))) a n) ∧
      CheckedTrace permissions u v ∧
      Eval.Dup.Step permissions keep VerifySequencePool.respond coreRV64EvalScriptBase
        0x5300 (child sp) old address array fresh [(ptr, signature), (address, key)] key v w ∧
      CheckedTrace permissions w s

/-- The original execution supplies the common allocation and
read history without reserving any extra memory for the backup. -/
theorem FromHandler.history (run : FromHandler sig hash signature key ptr address array fresh out) :
    HandlerHistory sig hash signature key ptr address array fresh out := by
  obtain ⟨s, origin, loop, frame⟩ := run
  have inputs := origin.inputs
  obtain ⟨old, v, w, path, step, after, _⟩ := origin
  obtain ⟨_, _, u, _, _, _, pushed, _, _, _, _, _, _, _, _, keep, first, _⟩ := path
  refine ⟨s, inputs, loop, frame, ?_, u, v, w, old, live, fun _ h => h, keep, first, step, after⟩
  intro sa kb
  have bounds : ∀ b ∈ ([(ptr, signature), (address, key)] : Core.StackItems.Items).map
      Prod.snd, b.length ≤ 520 := by simp [sa, kb]
  exact (VerifySequencePool.pairLayout VerifySequenceFixture.bounded pushed rfl bounds).2.1

/-- The loop's s1 still points at the original verifier stack. -/
theorem HandlerHistory.stack
    (run : HandlerHistory sig hash signature key ptr address array fresh out) :
    out.regs 9 = sp + 56 := by
  obtain ⟨_, start, loop, _⟩ := run
  obtain ⟨_, _, dst, state, _⟩ := start.frame
  exact (loop 9 (by decide)).trans (state.1.2.2.2.1.trans dst)

/-- The stack pointer in s1 still selects the caller's vector. -/
theorem FromHandler.stack (run : FromHandler sig hash signature key ptr address array fresh out) :
    out.regs 9 = sp + 56 := run.history.stack

/-- All linked images above the interpreter stack and below the
allocator area remain available to this continuation. -/
theorem HandlerHistory.code {base : Word} {image : Array (BitVec 8)}
    (run : HandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20)
    (part : VerifySequencePool.Images base image) (i : Nat)
    (atIndex : (VerifySequenceFixture.parts (118 :: 169 :: 20 :: (hash ++ [136, 172])))[i]? =
      some (.image base image))
    (ok : base.toNat % 2 = 0 ∧ 0x60000 ≤ base.toNat ∧ base.toNat + image.size ≤ 0x900000) :
    Text.Mapped base image out.mem ∧ TextAccess permissions base image.size := by
  obtain ⟨s, origin, _, frame, _⟩ := run
  have small : (118 :: 169 :: 20 :: (hash ++ [136, 172])).length ≤ 10000 := by simp [size]
  have loaded := text small part i atIndex ok
  have source := origin.maps loaded (away (by simp; omega))
  have temp : DisjointRead 0x7000 3224 base image.size := away (by simp; omega)
  have allocated : DisjointRead (reader 20) 20 base image.size :=
    away (by change 0x4405000 + 20 ≤ _ ∧ _ ∧ (_ ∨ _ ≤ 0x4405000); omega)
  refine ⟨fun j hj => ?_, loaded.2.1⟩
  have fit : j + 1 ≤ image.size := hj
  have eq := frame _ _ (temp.field j 1 fit) (allocated.field j 1 fit)
  rw [readByte, readByte] at eq
  apply Eq.trans _ (source j hj)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The two-push caller retains the original loaded images at the hash return. -/
theorem FromHandler.code {base : Word} {image : Array (BitVec 8)}
    (run : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20)
    (part : VerifySequencePool.Images base image) (i : Nat)
    (atIndex : (VerifySequenceFixture.parts (118 :: 169 :: 20 :: (hash ++ [136, 172])))[i]? =
      some (.image base image))
    (ok : base.toNat % 2 = 0 ∧ 0x60000 ≤ base.toNat ∧ base.toNat + image.size ≤ 0x900000) :
    Text.Mapped base image out.mem ∧ TextAccess permissions base image.size :=
  run.history.code size part i atIndex ok

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
