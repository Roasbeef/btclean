import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterReach

/-!
  # A concrete continuation for Core's RV64 version write

  Take a permitted response at each call. The last response retains
  its exact request and receiver so a caller can inspect both.

  Checked claims:
  * The selected transaction admits an execution with the first four
    bytes of its signing preimage at the SHA-256 write call.
  * The same execution reaches the count branch with those bytes.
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

open BtcLean.Serialize

/-- Every continuation proved for all version replies holds on at
least one actual path from the selected hash entry to the count test. -/
theorem VersionThrough.witness {verdict : Bool}
    (h : VersionThrough tx i coin input hash signature key method verdict P) :
    ∃ entry a call out, SelectedHash tx i coin hash signature.data method entry ∧
      localTest entry = verdict ∧ AtHashChoice tx.body i method entry a ∧
      AtVersion method a call ∧
      Request [] (Codec.encode tx.body.version) (coreRV64SignatureHashBase + 254) call ∧
      ShaReply.argument call.mem (call.regs 11) (call.regs 12) =
        (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          method.toUInt32).take 4 ∧
      Reply call out ∧ AtCount tx.body i method entry out ∧ P entry out := by
  let supplied := caller tx i coin
  obtain ⟨_, _, _, _, _, _, _, _, entry, _, _, _, _, _, origin, test,
    a, call, choice, version, request, arg, ⟨out, reply⟩, post⟩ :=
    CheckSigThrough.witness (supplied := supplied) h
  exact ⟨entry, a, call, out, origin, test, choice, version, request, arg, reply, post out reply⟩

/-- A selected matching input on the ordinary path admits a returned
write of the four-byte version from its actual transaction. -/
theorem existsVersion_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some method)
    (regular : ¬ (Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    ∃ entry a call out, SelectedHash tx i coin hash signature.data method entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      AtHashChoice tx.body i method entry a ∧
      AtVersion method a call ∧
      Request [] (Codec.encode tx.body.version) (coreRV64SignatureHashBase + 254) call ∧
      ShaReply.argument call.mem (call.regs 11) (call.regs 12) =
        (Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          method.toUInt32).take 4 ∧
      Reply call out ∧ AtCount tx.body i method entry out := by
  obtain ⟨entry, a, call, out, origin, test, choice, version, request, arg, reply, post, _⟩ :=
    (reachVersion_of_weight weight member ordered selected spent seq pk size same shape
      last regular).witness
  exact ⟨entry, a, call, out, origin, test, choice, version, request, arg, reply, post⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
