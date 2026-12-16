import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerReturn

/-!
  # Matching-key signature checks with an invalid public key shape

  Only the two original pushes and the matching locking script
  determine the checker arguments. No transaction fields or
  signature checking results are supplied by a responder.

  Checked claims:
  * Every such key reaches its measured tag and length decision.
  * An inconsistent key fails the independent SEC1 parser and
    the linked method returns zero to EvalChecksig +716.
  * A concrete chain of preceding responses has the same return.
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

/-- Every earlier admissible response reaches the linked shape test
with both input vectors and the independently derived active script. -/
theorem reachKeyShape {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash) :
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry t,
        AtChecker hash signature.data key.data ptr address array target u entry ∧
        KeyChecked hash signature.data key.data ptr address array entry t) := by
  apply (reachChecker seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, entered⟩
  have ⟨pos, bound⟩ := seq.bounds key (by simp)
  obtain ⟨t, check⟩ := entered.test size (seq.bounds signature (by simp)).2 pos bound
  exact ⟨entry, t, entered, check⟩

/-- Every key that fails the shape test is rejected by the independent
parser, and the linked ECDSA method returns false on all earlier replies. -/
theorem rejectKeyShape {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    Spend.keyParses key.data = false ∧
    ComparedThrough input.scriptSig.code.val hash signature.data key.data
      (fun array ptr address _ target u => ∃ entry back,
        KeyReturned hash signature.data key.data ptr address array target u entry back) := by
  refine ⟨Spend.keyParses_of_bad_shape bad, ?_⟩
  apply (reachKeyShape seq pk size same).extend
  intro array ptr address fresh call result target invoked before u site released
  rintro ⟨entry, t, entered, check⟩
  exact ⟨entry, check.rejected entered bad size⟩

/-- There is a preceding response chain returning false from
the virtual transaction method to the real +716 continuation. -/
theorem existsRejectedKey {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (bad : ¬ Spend.HasKeyShape key.data) :
    ∃ array ptr address target u entry back,
      KeyReturned hash signature.data key.data ptr address array target u entry back ∧
      back.pc = coreAMD64EvalCheckSigBase + 716 ∧ back.regs 0 = 0 := by
  obtain ⟨array, ptr, address, _, target, u, entry, back, returned⟩ :=
    (rejectKeyShape seq pk size same bad).2.witness
  exact ⟨array, ptr, address, target, u, entry, back, returned, returned.result⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
