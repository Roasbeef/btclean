import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerExit
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReject

/-!
  # Returning the signature result to the opcode

  With flags clear, the caller distinguishes execution success
  from the truth of the signature check.

  Checked claims:
  * Every response chain for the matching key returns to EvalScript
    with the output byte cleared when the key shape is invalid.
  * One such chain witnesses the exact return and result bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Checker
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle : State}

variable {heap heap' : Memory} {r : Nat → Word} {cursor : Word} {bytes : List UInt8}

variable {frag : List UInt8} {h deleted : Nat}

variable {i : Nat}

variable {start signed sigEntry keyEntry result : State} {target : Word}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A key of the wrong shape fails the independent parser and all
earlier response chains reach the successful helper return with
the signature result byte set to zero. -/
theorem rejectKeyShapeOutput {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    Spend.keyParses key.data = false ∧
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ done,
        CheckerExit hash signature.data key.data ptr address array target u done) := by
  obtain ⟨no, checked⟩ := rejectKeyShape seq pk size same bad
  refine ⟨no, ?_⟩
  apply checked.extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, back, rejected⟩
  exact rejected.leave size

/-- There is a checked return to EvalScript +13704 with the helper
success value one and the distinct signature result byte zero. -/
theorem existsRejectedOutput {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ array ptr address target u done,
      CheckerExit hash signature.data key.data ptr address array target u done ∧
      done.pc = coreAMD64EvalScriptBase + 13704 ∧ done.regs 0 = 1 ∧
      readLE done.mem (sp + 178) 1 = 0 := by
  obtain ⟨array, ptr, address, _, target, u, done, exit⟩ :=
    (rejectKeyShapeOutput seq pk size same bad).2.witness
  exact ⟨array, ptr, address, target, u, done, exit, exit.pc, exit.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
