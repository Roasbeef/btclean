import BtcLean.Impl.ISA.X86.VerifyZeroKeyEncodingRequest
import BtcLean.Impl.ISA.X86.VerifyItemEncodingArguments
import BtcLean.Impl.ISA.X86.VerifyItemEncodingEither
import BtcLean.Impl.ISA.X86.VerifyItemEncodingReady
import BtcLean.Impl.ISA.X86.VerifyItemFindScan
import BtcLean.Impl.ISA.X86.VerifyItemFindReturn

/-!
  # The signature encoding verdict with an empty key

  Core tests the key encoding only under other flags. The empty
  key passes this step, so the signature alone decides it.

  Checked claims:
  * A failed encoding returns to VerifyScript with status 23.
  * A permitted signature continues to the checker call.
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

variable {hash signature : List UInt8} {array : Word}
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
def ZeroKeyEncodingOutcome (flags : Script.Flags) (hash signature : List UInt8)
    (origin first result : State) : Prop :=
  let array := Core.SequencePool.headers 4
  Source hash result.mem ∧
  if Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer then
    ∃ t u, ItemEncodingFailure flags signature [] (signatureSlot signature) 0 array first t u ∧
      ItemEncodingExit signature [] (signatureSlot signature) 0 array origin.regs u result ∧
      ZeroKeyOriginal flags signature origin result.mem
  else
    ∃ t, ItemEncodingSuccess flags signature [] (signatureSlot signature) 0 array first t result ∧
      ZeroKeyCheckCaller flags signature origin result.mem

/-- The actual comparison and two original inputs force the same
DER verdict as Script. Neither branch requires a signature verdict. -/
theorem ZeroKeyEncodingRequest.resolve
    (h : ZeroKeyEncodingRequest flags hash signature origin target u first)
    (size : hash.length = 20) :
    ∃ result, ZeroKeyEncodingOutcome flags hash signature origin first result := by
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
    rw [ite_eq_right (by rw [yes]; exact nofun)]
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
  rw [ite_eq_left no]
  exact ⟨t, done, bad, exit, kept⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
