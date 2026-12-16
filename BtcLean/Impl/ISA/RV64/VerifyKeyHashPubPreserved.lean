import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubFailed

/-!
  # State preserved across the RV64 key verifier

  All writes during public key verification stop below the
  checker's stack pointer. In particular the vector bounds used for
  deallocation, helper frame and original operands are still live.

  Checked claims:
  * The dispatch and return preserve all unspilled checker registers.
  * The checker saves, local vector and higher caller memory survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open Core.SequencePool (signatureBuffer headers reader)
open VerifySequenceFixture (imageIndex executable)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp)
open Verify (child)

variable {a b c out x y z : State} {n : Nat}

open VerifySequenceFixture (kept live)
open Eval.Payload.Sequence (Store)

/-- Dispatch followed by register restoration preserves the
original checker guard, stack pointer and unspilled registers. -/
theorem AtPubParse.preserved (h : AtPubParse key s v t) (old : CheckerLive q s.regs)
    (restore : GetOp.Restored v.regs w.regs) : CheckerLive q w.regs := by
  obtain ⟨_, top, gp, tp, _, _, _, _, cell, _, _, _, s8, s9, s10, s11⟩ := restore
  obtain ⟨vt, vc, vg, vp, v8, v9, v10, v11⟩ := h.kept
  rw [CheckerLive, top, gp, tp, cell, s8, s9, s10, s11, vt, vc, vg, vp, v8, v9, v10, v11]
  exact ⟨rfl, rfl, old.2.2⟩

/-- The stack array and both operand ranges remain available after
the nested verifier, including the ownership facts needed for delete. -/
theorem PubWrites.store (h : PubWrites m heap)
    (old : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20) :
    Store permissions live heap (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20 := by
  have low : DisjointRead 0x7000 (deleteFrame.toNat - 0x7000) (sp + 56) 24 := away (by decide)
  exact ⟨old.pos, old.fits, old.header.after fun i hi => h _ _ (low.field i 8 hi),
    old.afterReads fun _ _ _ sep => h _ _ (sep _ _ (kept (by decide))), old.reader⟩

/-- The saved checker words retain their entry values. -/
theorem PubWrites.saved (h : PubWrites m heap) (old : CheckerSaved q m) :
    CheckerSaved q heap := by
  unfold PubWrites Framed at h
  simpa (disch := exact away (by decide)) only [CheckerSaved, h] using old

/-- Shortening the vector left its base and capacity intact. The
verifier frame lies below both fields the checker now reloads. -/
theorem PubWrites.bounds (h : PubWrites m heap)
    (old : Core.Output.Holds m (deleteFrame + 8) signatureBuffer
      (signatureBuffer + word signature.length) signature.dropLast) :
    readLE heap (deleteFrame + 8) 8 = signatureBuffer ∧
      readLE heap (deleteFrame + 24) 8 = signatureBuffer + word signature.length :=
  ⟨(h _ _ (away (by decide))).trans old.1.1, (h _ _ (away (by decide))).trans old.1.2.2⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original inputs, script code, helper spills and program
image survive the nested verifier. -/
theorem PubWrites.inputs (h : PubWrites m heap)
    (old : CodeMemory hash signature key ptr address array r m) (size : hash.length = 20) :
    CodeMemory hash signature key ptr address array r heap := by
  have limit : (Spend.keyHashCode hash signature).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have keep := h
  unfold PubWrites Framed at keep
  refine ⟨?_, h.guard old.guard, (h _ _ (away (by decide))).trans old.version,
    (h _ _ (away (by decide))).trans old.length, old.code.after ?_, h.store old.store,
    h.image old.image⟩
  · simpa (disch := exact away (by decide)) only [CheckSaved, keep] using old.saved
  exact fun _ lt => Framed.byte h (away (by decide)) (lt.trans_le limit)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
