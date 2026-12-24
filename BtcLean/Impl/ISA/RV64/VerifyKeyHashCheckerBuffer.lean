import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckerTransferCases

/-!
  # Keeping the RV64 caller outside the signature copy

  The allocation was obtained for the full signature. Its frame covers
  all bytes the copy can change, including the final hash mode.

  Checked claims:
  * The script, both original payloads and every saved word survive.
  * The copied key remains in its own array above the signature header.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers)
open VerifySequenceFixture (readable regs releases)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open Tokenizer (Keeps)

variable {out : State}

open VerifyWitness (allocate)
open Core.SequencePool (signatureBuffer)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A signature copy inside its fresh allocation preserves the script
code, both original vectors, the guard and the helper's saved words. -/
theorem CodeMemory.signatureBufferWrite (h : CodeMemory hash signature key ptr address array r m)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer signature.length)
    (frame : Framed m heap signatureBuffer signature.length) :
    CodeMemory hash signature key ptr address array r heap := by
  have small : signature.length ≤ 784 := by omega
  have keep : GrowthReads signature.length m heap := fun _ _ _ _ gap => frame _ _ gap
  have limit : (Spend.keyHashCode hash signature).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> decide
  have gap : DisjointRead signatureBuffer signature.length (lockAt 0) 25 :=
    bufferGap small (by decide)
  refine ⟨?_, (frame _ _ (bufferGap small (by decide))).trans h.guard,
    (frame _ _ (bufferGap small (by decide))).trans h.version,
    (frame _ _ (bufferGap small (by decide))).trans h.length,
    h.code.after fun _ hi => frame.byte gap (hi.trans_le limit),
    keep.store small fresh h.store, h.image.toScript.buffer frame small⟩
  unfold Framed at frame
  simpa (disch := exact bufferGap small (by decide)) only [CheckSaved, frame] using h.saved

/-- The checker retains the local key and all return data while
the original signature bytes are copied to the fresh region. -/
theorem CheckerMemory.signatureBufferWrite
    (h : CheckerMemory hash signature key ptr address array r q m)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (keyBound : key.length ≤ 65)
    (fresh : Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 signatureBuffer signature.length)
    (frame : Framed m heap signatureBuffer signature.length) :
    CheckerMemory hash signature key ptr address array r q heap := by
  have small : signature.length ≤ 784 := by omega
  have gap : DisjointRead signatureBuffer signature.length checkedKey 65 :=
    bufferGap small (by decide)
  refine ⟨?_, h.inputs.signatureBufferWrite size bound fresh frame,
    h.bytes.after fun _ hi => frame.byte gap (hi.trans_le keyBound)⟩
  unfold Framed at frame
  simpa (disch := exact bufferGap small (by decide)) only [CheckerSaved, frame] using h.saved

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
