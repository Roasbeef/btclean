import BtcLean.Impl.ISA.X86.VerifyUnlockInputsResult

/-!
  # The complete method-one input loop from its selected caller

  The version and input count replies feed the same record loop.
  Each record gets independent writer scratch and only the signing
  input has an additional script payload call.

  Checked claims:
  * Every earlier reply leads to the output stage for all choices
    of input scratch, preserving the independent initial Script result.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}
  {j n : Nat} {bytes data : List UInt8} {start s y next : State} {scratch first second : Memory}

open BtcLean.Serialize

variable {body : TxBody} {mid : State}

open BtcLean.Impl.ISA.TokenizerImages
variable {pos : Nat} {counting : Bool}

variable {sig pub : Script.Token} {coins : List Coin} {b : BtcLean.Block}

/-- The complete count path and every subsequent input response
lead to a continuation at the output stage. -/
def InputsThrough (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (sig pub : Script.Token) (size : hash.length = 20)
    (next : State → State → State → State → Prop) : Prop :=
  CountThrough tx i input coin hash sig pub fun d s out =>
    ∀ work extra, ∃ y, InputsWritten tx.body i coin input hash sig.data size out y work extra ∧
      next d s out y

/-- A continuation after every input write follows the same selected
caller and the same version and count responses. -/
theorem reachInputs (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1)
    {next : State → State → State → State → Prop}
    (after : ∀ {ptr address array v u t d ctor back call scratch s start out first second
        work extra y},
      VersionWritten tx i coin hash sig.data pub.data ptr address array
        v u t d ctor back call scratch s →
      CountWritten tx i hash sig.data s start out first second →
      InputsWritten tx.body i coin input hash sig.data size out y work extra → next d s out y) :
    InputsThrough tx i input coin hash sig pub size next := by
  apply reachCount limits selected seq pk size same good last
  intro ptr address array v u t d ctor back call scratch s start out first second version count
    work extra
  obtain ⟨y, inputs⟩ :=
    count.writeInputs version limits selected size (seq.bounds sig (by simp)).2 work extra
  exact ⟨y, inputs, after version count inputs⟩

/-- A selected method-one block input reaches the output stage with
the exact input prefix and the same decision as the independent test. -/
theorem reachInputs_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [sig, pub])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 pub.data = hash)
    (good : Spend.HasKeyShape pub.data) (last : sig.data.getLast? = some 1) :
    InputsThrough tx i input coin hash sig pub size (fun d _ out y =>
      decisionTest d = Script.scriptCheck .none coins i tx ∧
      Scan.Framed out.mem y.mem (scratchAt compactLink) 4896 ∧
      Core.Sha.Buffered y.mem writerContext
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash sig.data) tx.body i 1).take
          (inputsLength tx.body hash sig.data))) := by
  apply reachInputs (Spend.TxLimits.of_weight weight member) selected seq pk size same good last
  intro ptr address array v u t d ctor back call scratch s start out first second work extra y
    version _ inputs
  exact ⟨version.decision.agrees weight member ordered selected spent seq pk size same good,
    inputs.frame, inputs.result.2.2.2.2.1⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
