import BtcLean.Impl.ISA.X86.VerifyItemEncodingReady
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReads
import BtcLean.Impl.ISA.X86.VerifySavedPairEncodingFields
import BtcLean.Impl.ISA.X86.VerifyItemEncodingArguments
import BtcLean.Impl.ISA.X86.VerifyItemEncodingEither
import BtcLean.Impl.ISA.X86.VerifyItemFindScan
import BtcLean.Impl.ISA.X86.VerifyItemFindReturn
import BtcLean.Impl.ISA.X86.VerifyZeroKeyCheckCaller
import BtcLean.Impl.ISA.X86.VerifyZeroKeyPushRoute

/-!
  # The failure frame at the signature check with an empty key

  Rejecting the signature encoding frees the scriptCode and
  returns through the helper's saved registers.

  Checked claims:
  * The measured script size and saved registers survive FindAndDelete.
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

variable {call builder fin checked origin : State}

/-- The size written by deletion and the saved registers in the
original invocation determine all fields used by DER cleanup. -/
theorem ItemEncodingReady.errorFrame
    (h : ItemEncodingReady hash signature [] (signatureSlot signature) 0 array buffer last s t done
        out first)
    (inv : ZeroKeySigInvocation flags hash signature origin checked entry call)
    (b : ItemBuiltPush hash signature [] (signatureSlot signature) 0 array buffer call builder fin
        last)
    (caller : ZeroKeyCheckCaller flags signature origin first.mem)
    (size : hash.length = 20) (limit : signature.length ≤ 520) :
    EncodingFrame first.mem := by
  have keep (a : Word) (n : Nat) (below : DisjointRead findScratch 288 a n)
      (status : DisjointRead (helperSP + 8) 4 a n)
      (script : DisjointRead scriptCode 32 a n) : readLE first.mem a n = readLE last.mem a n :=
    (h.reads a n below status).trans (h.returned.writes a n below script)
  refine ⟨⟨(findAndDelete (payToPubKeyHashScript hash) (pushEncoding signature)).length,
    ?_, ?_⟩, ?_, ?_, ?_, caller.2.2⟩
  · rw [h.reads]
    · exact h.returned.count
    all_goals exact separate (by decide) (by decide) (by decide)
  · rw [Spend.keyHashDeletion_length size limit]
    omega
  · rw [keep, keep (0x6000 + 40) 8]
    · exact b.pushed.guard
    all_goals exact separate (by decide) (by decide) (by decide)
  · rw [keep]
    · exact b.pushed.saved.2.1.trans inv.frame.1
    all_goals exact separate (by decide) (by decide) (by decide)
  rw [keep]
  · exact b.pushed.link
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
