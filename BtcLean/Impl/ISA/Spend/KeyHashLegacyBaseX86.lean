import BtcLean.Impl.ISA.X86.EngineWitnessLegacyInputs
import BtcLean.Impl.ISA.Spend.KeyHashLegacyX86

/-!
  # The x86-64 P2PKH signing inputs at baseSigVerifier.Verify

  The two accepted parser responses select the legacy wrapper.
  The wrapper reads the tag and calls the base method on the
  embedded receiver. We read back the signing inputs again at
  that actual call, before executing the base method.

  Checked claims:
  * The wrapper enters the linked base method with the original
    transaction, script, signature and key.
  * The base method's argument determines the same legacy digest
    and independent Script result for all prior scratch choices.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness (old)
open BtcLean.Impl.ISA.X86.EngineWitness
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The checked legacy wrapper reaches the base verifier with
the original signing arguments and the linked return addresses.
The outer verifier starts eight bytes before the new argument. -/
def XLegacyBase (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let pk := payToPubKeyHashScript hash
  let m := verifierMemory tx.body i input sig hash
  let r := Split.regs i pk
  (∃ entry : Entry (X86.UserSpan permissions.readable) m old (r 7) (r 6) i
      tx.body.inputs.val.length sig.length, entry.script = 0xc000 ∧
    entry.cap = word sig.length ∧
    ∀ j (hj : j < sig.length), m (entry.script + word j) = sig[j].toBitVec) ∧
  r 8 = 0 ∧ r 0 = 0x9000 ∧ r 3 = word pk.length ∧ r 1 = word pk.length ∧
  (∀ j (hj : j < pk.length), m (r 0 + word j) = pk[j].toBitVec) ∧
  CheckSigThroughIn m i sig hash signature key fun a =>
    ∃ s t u out method, KeyParserEntry m tx.body i sig hash signature key a s t u out method ∧
      Parsed t out method signature key fun v => ∃ w y b d z r x,
        ParseReturned t v w method signature key ∧ VerifierSelected t w y ∧
        VerifierRecord t y b ∧ Constructed b d ∧ Copied signature d z ∧
        Routed z r ∧ z.regs 7 = 0 ∧ SigVerifierCall z r ∧
        LegacyVerifier.At r.mem (r.regs 0) tx.body i hash signature.data key.data method ∧
        LegacyMethod r x ∧
        LegacyVerifier.At x.mem (x.regs 0 - 8) tx.body i hash signature.data key.data method ∧
        LegacyVerifier.scriptCode x.mem (x.regs 0 - 8) = keyHashCode hash signature.data ∧
        LegacyVerifier.digest x.mem (x.regs 0 - 8) =
          Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32 ∧
        verdict = Ecdsa.verifyEncoded false (TxRead.slice x.mem (x.regs 0 + 56))
          (TxRead.slice x.mem (x.regs 0 + 32)) (LegacyVerifier.digest x.mem (x.regs 0 - 8)).bytes

/-- The selected input reaches the legacy base method with the
same signing operands used by Script after two successful parses. -/
theorem xLegacyBase (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyBase tx i input hash signature key (scriptCheck .none coins i tx) := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ :=
    xLegacyDigest bounds ordered selected spent unlock locking size same passed
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a caller _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, done, choice, back, built, copy, route, ok, call, arg, _⟩
  have parser := entry.encoding.parser
  obtain ⟨x, step⟩ := route.base copy built back choice done parser caller ok
  have now := step.inputs route copy built back choice done parser bounds selected rfl unlock
    size ok arg
  refine ⟨w, y, b, d, z, r, x, done, choice, back, built, copy, route, ok, call, arg, step, now,
    now.code size, now.digest size, ?_⟩
  have verdict := now.agrees ordered selected spent unlock locking size same
  simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
    using! verdict

/-- The same embedded receiver and signing digest are available for
the selected transaction of a block within the weight limit. -/
theorem xLegacyBase_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyBase tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyBase (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
