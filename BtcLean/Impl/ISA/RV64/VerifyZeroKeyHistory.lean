import BtcLean.Impl.ISA.RV64.VerifyKeyHashLive
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReplayHash

/-!
  # The checked origin of a HASH160 result with a null duplicate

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
def EmptyHistory (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (out : State) : Prop :=
  ∃ s, VectorInput hash signature key ptr address array fresh s ∧
    LoopRegs s.regs out.regs ∧ HashFrame s.mem out.mem ∧
    (signature.length ≤ 520 → key.length ≤ 520 →
      Core.SequencePool.Earlier live [(ptr, signature), (address, key)]) ∧
    array = Core.SequencePool.headers 4 ∧ fresh = 0 ∧ key = [] ∧
    VerifySequencePool.index out.mem = 2 ∧
    ∃ (u v w : State) (keep : Word → Prop), (∀ x, live x → keep x) ∧
      (∀ a n, Verify.Protected live sp VerifyWitness.low (regs 15) a n →
        readLE u.mem a n = readLE (memory sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))) a n) ∧
      CheckedTrace permissions u v ∧
      Eval.Dup.EmptyStep keep (child sp) [(ptr, signature), (address, key)] v w ∧
      CheckedTrace permissions w s

/-- The loop's s1 still points at the original verifier stack. -/
theorem EmptyHistory.stack
    (run : EmptyHistory sig hash signature key ptr address array fresh out) :
    out.regs 9 = sp + 56 := by
  obtain ⟨_, start, loop, _⟩ := run
  obtain ⟨_, _, dst, state, _⟩ := start.frame
  exact (loop 9 (by decide)).trans (state.1.2.2.2.1.trans dst)

/-- All linked images above the interpreter stack and below the
allocator area remain available to this continuation. -/
theorem EmptyHistory.code {base : Word} {image : Array (BitVec 8)}
    (run : EmptyHistory sig hash signature key ptr address array fresh out)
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

/-- The next token after the linked HASH160 handler is still the
original 20-byte hash push followed by EQUALVERIFY and CHECKSIG. -/
theorem EmptyHistory.rest
    (run : EmptyHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.ScriptRange out.mem (0x10000 + 2) (0x10000 + 25) (20 :: (hash ++ [136, 172])) := by
  obtain ⟨_, origin, _, frame, _⟩ := run
  apply origin.rest.after
  intro i hi
  have bound : i < 23 := by simpa [size] using hi
  exact frame.byte (away (by decide)) (away (by decide)) bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open Core.SequencePool (headers)
open BtcLean.Script (Flags)

variable [supplied : Core.CallerMemory (BitVec 64)] {sig hash : List UInt8}
  {signature : Script.Token} {flags : Flags} {s t out : State}

/-- The hash return records the same stack, header expansion, index
and protected caller as the particular verifier path that reached it. -/
theorem ZeroKeyHashEntry.history (h : ZeroKeyHashEntry flags sig hash signature s t)
    (size : hash.length = 20)
    (done : NullDigestReturn flags signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 t out) :
    KeyHash.EmptyHistory sig hash signature.data [] (firstPtr signature.data) 0
      (headers 4) 0 out := by
  obtain ⟨w, dup, after⟩ := h.path
  obtain ⟨v, first, step⟩ := dup.path
  exact ⟨t, h.inputs size, done.loop, done.frame, fun bound _ => zeroKeyEarlier bound,
    rfl, rfl, rfl, h.index done, s, v, w, lockLive, moreLive, h.lock.keep, first, step, after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
