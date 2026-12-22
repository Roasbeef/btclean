import BtcLean.Impl.ISA.X86.VerifySavedPairMethodRejected

/-!
  # The flagged helper resumes with a rejected key

  A matching commitment and a signature passing the selected
  DER rule reach the original key test. An inconsistent key
  length or tag takes the linked rejecting epilogue.

  Checked claims:
  * Every permitted comparison reaches a false checker RET.
  * A concrete execution restores the original flag word.
  * The verifier and original stack copy survive to +716.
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
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

open Core.SequencePool (signatureBuffer)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Script (payToPubKeyHashScript findAndDelete pushEncoding)

variable {buffer : Word} {last first middle after done : State}
  {flags : Script.Flags}


open BtcLean.Secp256k1
variable {origin target result signed checked call builder fin back : State}
variable {input : TxIn} {coin : Coin} {left right : Script.Token}

/-- The flagged invocation returns from the reached checker with
a malformed key, no copied inputs and the original caller intact. -/
def BadMethod [Core.CallerMemory (BitVec 64)] (flags : Script.Flags)
    (hash signature key : List UInt8) (ptr address : Word)
    (s target u entry back : State) : Prop :=
  ∃ result, MethodRoute flags hash signature key ptr address s target u result entry ∧
    MethodRejected hash signature key ptr address (Core.SequencePool.headers 4) entry back ∧
    back.regs 13 = Eval.Consensus.argument flags ∧ CheckCaller flags signature key s back.mem

/-- DERSIG either permits the measured signature or is disabled.
The matching key with a malformed shape then induces a false
checker return along each admitted comparison path. -/
theorem rejectMethod (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (bad : ¬ Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ThroughCompare flags
      (flagMemory m empty input.scriptSig.code.val coin.output.scriptPubKey.code.val)
      input.scriptSig.code.val hash left.data right.data fun ptr address s target u =>
        ∃ entry back,
          BadMethod flags hash left.data right.data ptr address s target u entry back := by
  intro supplied
  apply (reachMethod m empty flags seq pk size same strict).extend
  intro ptr address s call result target invoked out u _ _ _ reached
  obtain ⟨z, entry, t, route, key⟩ := reached
  have keep := route
  obtain ⟨_, _, _, _, gate, caller⟩ := route
  obtain ⟨back, failed⟩ := gate.reject key bad size
  exact ⟨entry, back, z, keep, failed, failed.caller gate caller⟩

/-- The matching input and measured malformed key have a concrete
execution returning zero to +716 with the original flags restored. -/
theorem existsRejectedMethod (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 right.data = hash)
    (strict : flags.derSig = true → Der.isStrict left.data.dropLast = true)
    (bad : ¬ Spend.HasKeyShape right.data) :
    let _supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
    ∃ ptr address s target u entry back,
      BadMethod flags hash left.data right.data ptr address s target u entry back ∧
      back.pc = coreAMD64EvalCheckSigBase + 716 ∧ back.regs 0 = 0 ∧
      back.regs 13 = Eval.Consensus.argument flags := by
  intro supplied
  obtain ⟨ptr, address, s, target, u, entry, back, reached⟩ :=
    (rejectMethod m empty flags seq pk size same strict bad).witness
  refine ⟨ptr, address, s, target, u, entry, back, reached, ?_⟩
  obtain ⟨_, _, failed, mask, _⟩ := reached
  exact ⟨failed.result.1, failed.result.2, mask⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
