import BtcLean.Impl.ISA.X86.VerifyUnlockFlagExit

/-!
  # The consensus word selects the signature encoding exit

  The saved caller and the reader bounds are carried on the same
  entry as the original two operands. The encoding result decides
  whether the interpreter returns now or checks the key.

  Checked claims:
  * The independent encoding verdict distinguishes the two checked continuations.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open Core.SequencePool (reader)

/-- A successful encoding verdict reaches the linked key continuation.
A failed verdict returns to the original verifier with status 23. -/
theorem EncodingInput.checkOrReturn {r : Nat → Word}
    (h : EncodingInput flags signature key array ptr address s)
    (frame : EncodingFrame s.mem) (slot : s.regs 12 = array + 24)
    (script : Mapped coreAMD64EvalScriptBase coreAMD64EvalScript s.mem)
    (image : Mapped coreAMD64CheckPubKeyEncodingBase coreAMD64CheckPubKeyEncoding s.mem)
    (del : Mapped coreAMD64SizedDeleteBase coreAMD64SizedDelete s.mem)
    (data : readLE s.mem (sp + 288#64) 8 = reader 20)
    (limit : readLE s.mem (sp + 304#64) 8 = reader 20 + word 20)
    (stack : r 4 = sp + 1848)
    (caller : Eval.Retained permissions s.mem sp 0x6000 (coreAMD64VerifyScriptBase + 523) r) :
    ∃ t u,
      (Script.Interpreter.checkSignatureEncoding flags signature = .ok () ∧
        EncodingSuccess flags signature key ptr address array s t u) ∨
      (Script.Interpreter.checkSignatureEncoding flags signature = .error .sigDer ∧
        EncodingFailure flags signature key ptr address array s t u ∧
        ∃ v, EncodingExit signature key ptr address array r u v) := by
  obtain ⟨t, u, done | ⟨failed, reached⟩⟩ := h.checkBoth frame slot script image
  · exact ⟨t, u, .inl done⟩
  exact ⟨t, u, .inr ⟨failed, reached, reached.exit script del data limit stack caller⟩⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
