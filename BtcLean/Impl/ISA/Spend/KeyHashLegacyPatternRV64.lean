import BtcLean.Impl.ISA.RV64.EngineWitnessPatternEntry
import BtcLean.Impl.ISA.Spend.KeyHashLegacyRemovalRV64

/-!
  # The first byte allocation for the full RV64 removal pattern

  Checked claims:
  * The original selected input reaches the byte allocator with
    the complete encoded signature length and mapped descriptor.
  * Further proofs can retain the exact same path and signing
    readbacks while continuing from the entry to removeSignature.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- Continue from the same removal call after measuring the two
slice arguments and reconstructing the independent signing digest. -/
def RVLegacyThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) (next : State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := payToPubKeyHashScript hash
  let m := verifierMemory tx.body i input sig hash
  let r := Split.regs i pk
  (∃ entry : Entry (RV64.DataAccess permissions.readable) m old (r 13) (r 14) i
      tx.body.inputs.val.length sig.length, entry.script = 0xc000 ∧
    entry.cap = word sig.length ∧
    ∀ j (hj : j < sig.length), m (entry.script + word j) = sig[j].toBitVec) ∧
  r 15 = 0 ∧ r 10 = 0x9000 ∧ r 11 = word pk.length ∧ r 12 = word pk.length ∧
  (∀ j (hj : j < pk.length), m (r 10 + word j) = pk[j].toBitVec) ∧
  CheckSigThroughIn m i sig hash signature key fun a =>
    ∃ s t u out method, KeyParserEntry m tx.body i sig hash signature key a s t u out method ∧
      Parsed t out method signature key fun v => ∃ w y b d z r x j,
        ParseReturned t v w method signature key ∧ VerifierSelected t w y ∧
        VerifierRecord t w y b ∧ Constructed b d ∧ Copied signature d z ∧
        Routed z r ∧ z.regs 13 = 0 ∧ SigVerifierCall z r ∧
        LegacyVerifier.At r.mem (r.regs 10) tx.body i hash signature.data key.data method ∧
        LegacyMethod r x ∧
        LegacyVerifier.At x.mem (x.regs 10 - 8) tx.body i hash signature.data key.data method ∧
        LegacyVerifier.scriptCode x.mem (x.regs 10 - 8) = keyHashCode hash signature.data ∧
        LegacyVerifier.digest x.mem (x.regs 10 - 8) =
          Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32 ∧
        RemovalCall m hash signature t x j ∧
        findAndDelete (ShaReply.argument j.mem (j.regs 10) (j.regs 11))
            (pushEncoding (ShaReply.argument j.mem (j.regs 13) (j.regs 14))) =
          keyHashCode hash signature.data ∧
        verdict = Ecdsa.verifyEncoded false (TxRead.slice x.mem (x.regs 10 + 56))
          (TxRead.slice x.mem (x.regs 10 + 32))
          (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes ∧
        next j

/-- Any extension at the same helper entry preserves all earlier
service responses and the legacy script and digest readbacks. -/
theorem RVLegacyThrough.advance {verdict : Bool} {P Q : State → Prop}
    (path : RVLegacyThrough tx i input hash signature key verdict P)
    (more : ∀ {m t x j}, RemovalCall m hash signature t x j → P j → Q j) :
    RVLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result, rest⟩
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result, more reached rest⟩

/-- The linked helper requests a fresh byte slice whose capacity
is exactly the encoded size of the selected signature. -/
def RVLegacyPattern (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  RVLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l

/-- The selected signature's true length determines the branch,
return link, descriptor and capacity at the allocator entry. -/
theorem rvLegacyPattern (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyPattern tx i input hash signature key (scriptCheck .none coins i tx) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ :=
    rvLegacyRemoval bounds ordered selected spent unlock locking size same passed
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result⟩
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result,
    reached.allocate step route copy built back choice done entry.encoding.parser
      bounds selected unlock size⟩

/-- The allocator receives the exact encoded capacity on each
such selected input of a block within the weight limit. -/
theorem rvLegacyPattern_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    RVLegacyPattern tx i input hash signature key (scriptCheck .none coins i tx) :=
  rvLegacyPattern (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
