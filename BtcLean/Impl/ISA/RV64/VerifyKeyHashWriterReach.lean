import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterPath

/-!
  # RV64 Core from the loaded P2PKH caller through the first write

  The continuation receives both the actual hash entry and the state
  returned by the write service. Its result is independent of the
  scratch space and volatile registers that service chooses.

  Checked claims:
  * A selected matching input on the ordinary legacy path reaches
    the count branch with its own version in the receiver.
  * The next proof can extend that same execution for all responses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}

variable {verdict : Bool}

/-- The matching caller and its signature arguments reach the version
write. Every permitted reply satisfies the continuation. The verdict is
the expected check at hash entry, before the actual digest is finished. -/
def VersionThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (method : UInt8)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let _ := caller tx i coin
  CheckSigThrough input.scriptSig.code.val hash signature.data key.data
    fun ptr address array s =>
      ∃ (t w u v entry : State), signature.data.getLast? = some method ∧
        AtChecker hash signature.data key.data ptr address array s t w ∧
        CheckerAllocated hash signature.data key.data ptr address array t.regs w u ∧
        CheckerTransferred hash signature.data key.data ptr address array t.regs w.regs u v ∧
        AtSignatureHash hash signature.data key.data ptr address array t.regs w.regs
          method v entry ∧
        SelectedHash tx i coin hash signature.data method entry ∧ localTest entry = verdict ∧
        VersionPath tx i (Spend.keyHashCode hash signature.data) method entry (next entry)

/-- A matching selected input taking the ordinary branch reaches the
first signing write, then the count test with the original version. -/
theorem reachVersion_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    VersionThrough tx i coin input hash signature key method (Script.scriptCheck .none coins i tx)
      (fun _ _ => True) := by
  let supplied := caller tx i coin
  apply (reachSelected_of_weight weight member ordered selected spent seq pk size same shape).extend
  rintro ptr address array s _ ⟨actual, t, w, u, v, entry, atEnd, checker, grant, copied, call,
    origin, test⟩
  have eq := Option.some.inj (atEnd.symm.trans last)
  subst actual
  exact ⟨t, w, u, v, entry, last, checker, grant, copied, call, origin, test,
    submitVersion call (Spend.TxLimits.of_weight weight member) selected size regular⟩

/-- Any proof at the count test extends the original path for every
choice made by the earlier services and the version write. -/
theorem VersionThrough.extend
    (h : VersionThrough tx i coin input hash signature key method verdict P)
    (step : ∀ {ptr address array r q v entry out},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q method v entry →
      SelectedHash tx i coin hash signature.data method entry →
      AtCount tx.body i method entry out → P entry out → Q entry out) :
    VersionThrough tx i coin input hash signature key method verdict Q := by
  let supplied := caller tx i coin
  apply CheckSigThrough.extend h
  rintro ptr address array s _ ⟨t, w, u, v, entry, last, checker, grant, copied, call,
    origin, test, a, b, choice, version, request, arg, existsReply, post⟩
  refine ⟨t, w, u, v, entry, last, checker, grant, copied, call, origin, test,
    a, b, choice, version, request, arg, existsReply, ?_⟩
  intro out reply
  obtain ⟨result, cont⟩ := post out reply
  exact ⟨result, step call origin result cont⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
