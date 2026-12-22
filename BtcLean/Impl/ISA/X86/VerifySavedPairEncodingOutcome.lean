import BtcLean.Impl.ISA.Spend.KeyHashFlags
import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingRequest

/-!
  # The flag-dependent signature encoding result on the same caller

  DERSIG tests the body before the final hash-type byte. With
  DERSIG clear, or with a strict body, the key check succeeds.
  A non-strict body with DERSIG set exits the interpreter before
  a signature checker can influence the result.

  Checked claims:
  * Signature and key encoding success reaches EvalChecksig +685.
  * A DER failure returns to VerifyScript +523 with status 23.
  * Both outcomes preserve the original verifier state and saved pair.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.Encoding

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}

variable [supplied : Core.CallerMemory (BitVec 64)]

open BtcLean.Secp256k1

variable {origin target result : State}

/-- The concrete DER check selects either the failed interpreter
return or the successful key encoding continuation. -/
def EncodingOutcome (flags : Script.Flags) (hash signature key : List UInt8) (ptr address : Word)
    (origin first result : State) : Prop :=
  let array := Core.SequencePool.headers 4
  Source hash result.mem ∧
  if flags.derSig && !Der.isStrict signature.dropLast then
    ∃ t u, EncodingFailure flags signature key ptr address array first t u ∧
      EncodingExit signature key ptr address array origin.regs u result ∧
      Original flags signature key origin result.mem
  else
    ∃ t, EncodingSuccess flags signature key ptr address array first t result ∧
      CheckCaller flags signature key origin result.mem

/-- The actual comparison and two original inputs force the same
DER verdict as Script. Neither branch requires a signature verdict. -/
theorem EncodingRequest.resolve
    (h : EncodingRequest flags hash signature key ptr address origin target u first)
    (size : hash.length = 20) :
    ∃ result, EncodingOutcome flags hash signature key ptr address origin first result := by
  have caller := h.caller
  obtain ⟨image, del⟩ := h.source.inputCode size
  obtain ⟨t, done, ⟨yes, ok⟩ | ⟨no, bad, result, exit⟩⟩ :=
    h.input.checkOrReturn (r := origin.regs) h.frame h.slot image (h.source.encoding size).2
      del caller.2.1.1 caller.2.1.2.2 caller.1.caller.1.2.2.1 caller.1.caller.2.1
  · have keep : CheckKeeps first.mem done.mem :=
      fun a n _ gap => ok.reads a n (gap.storeField 3688 192 (by decide))
    have src := h.source.after (heap := done.mem) fun a n safe =>
      ok.reads a n (safe.2.storeField 3688 192 (by decide))
    refine ⟨done, src, ?_⟩
    rw [Spend.keyHash_encoding flags h.input.bytes.1] at yes
    split
    · split at yes <;> simp_all only [reduceCtorEq]
    exact ⟨t, ok, caller.after keep⟩
  have read (a : Word) (n : Nat)
      (gap : DisjointRead (scratchAt (sp - 8)) 4104 a n)
      (status : DisjointRead (registers 9) 4 a n) :
      readLE result.mem a n = readLE first.mem a n := by
    rw [exit.2.2.2.2.2.1]
    exact bad.reads gap status
  have src := h.source.after (heap := result.mem) fun a n safe =>
    read a n safe.2 (safe.1.2.2.2 (by decide))
  have kept := caller.1.after (out := result.mem) fun a n safe =>
    read a n safe.2.1 safe.2.2.2.2.2
  refine ⟨result, src, ?_⟩
  rw [Spend.keyHash_encoding flags h.input.bytes.1] at no
  split
  · exact ⟨t, done, bad, exit, kept⟩
  split at no <;> simp_all only [reduceCtorEq]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
