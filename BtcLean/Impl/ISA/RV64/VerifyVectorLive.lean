import BtcLean.Impl.ISA.RV64.VerifyKeyHashLive
import BtcLean.Impl.ISA.RV64.VerifyVectorHandler

/-!
  # The checked origin of a HASH160 result with optional allocations

  Checked claims:
  * The saved DUP trace pins the stack register and the helper text to the same handler.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Tokenizer (word)

set_option maxRecDepth 65536

open VerifySequenceFixture (live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x v w u : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s a out : State}
open VerifySequenceFixture (regs text)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The two starts differ in the verifier's saved stack, but use
the same growth sites and carry the same protected external reads.
The checked path through DUP and the hash frame share the same state. -/
def VectorHandlerHistory (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (out : State) : Prop :=
  ∃ s, VectorInput hash signature key ptr address array fresh s ∧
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

/-- The loop's s1 still points at the original verifier stack. -/
theorem VectorHandlerHistory.stack
    (run : VectorHandlerHistory sig hash signature key ptr address array fresh out) :
    out.regs 9 = sp + 56 := by
  obtain ⟨_, start, loop, _⟩ := run
  obtain ⟨_, _, dst, state, _⟩ := start.frame
  exact (loop 9 (by decide)).trans (state.1.2.2.2.1.trans dst)

/-- All linked images above the interpreter stack and below the
allocator area remain available to this continuation. -/
theorem VectorHandlerHistory.code {base : Word} {image : Array (BitVec 8)}
    (run : VectorHandlerHistory sig hash signature key ptr address array fresh out)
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
