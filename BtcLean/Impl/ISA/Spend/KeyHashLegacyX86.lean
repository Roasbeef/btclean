import BtcLean.Impl.ISA.X86.EngineWitnessLegacyCall

/-!
  # The selected x86-64 signature check and its legacy digest

  At the actual method entry the Go verifier's engine, script,
  signature and hash type determine the legacy signing digest.
  Verification over those arguments is the independent Script
  result. This concerns the method inputs, before its execution.

  Checked claims:
  * When both parsers accept, the checked call reaches the signature
    verifier with the selected input and all four live byte slices.
  * FindAndDelete and the legacy digest agree with Script on this
    memory, for every admitted prior service scratch choice.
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

/-- The selected x86-64 caller reaches the linked signature method.
Its receiver determines the script code and legacy digest. Checking
the two received slices against that digest yields the given verdict. -/
def XLegacyDigest (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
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
      Parsed t out method signature key fun v => ∃ w y b d z r,
        ParseReturned t v w method signature key ∧ VerifierSelected t w y ∧
        VerifierRecord t y b ∧ Constructed b d ∧ Copied signature d z ∧
        Routed z r ∧ z.regs 7 = 0 ∧ SigVerifierCall z r ∧
        LegacyVerifier.At r.mem (r.regs 0) tx.body i hash signature.data key.data method ∧
        LegacyVerifier.scriptCode r.mem (r.regs 0) = keyHashCode hash signature.data ∧
        LegacyVerifier.digest r.mem (r.regs 0) =
          Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32 ∧
        verdict = Ecdsa.verifyEncoded false (TxRead.slice r.mem (r.regs 0 + 64))
          (TxRead.slice r.mem (r.regs 0 + 40)) (LegacyVerifier.digest r.mem (r.regs 0)).bytes

/-- On a matching key hash and two successful parses, the selected
x86-64 receiver contains the exact inputs to the independent Script
signature check with all flags clear. -/
theorem xLegacyDigest (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyDigest tx i input hash signature key (scriptCheck .none coins i tx) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  let e := SplitFixture.entryIn (permit := X86.UserSpan permissions.readable)
    valid fit ok (fun _ _ hi => readable (hi.trans (by decide)))
  refine ⟨⟨e, rfl, rfl, SplitFixture.unlockingIn ok⟩,
    rfl, rfl, rfl, rfl, SplitFixture.lockingIn ok, ?_⟩
  apply CheckSigThroughIn.continueWith (verifierClassified bounds selected rfl unlock size same)
  rintro _ a _ _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, done, y, choice, b, back, d, built, z, copy, r, route, classed⟩
  have ok := classed.1.mpr passed
  have atCall := route.legacy copy built back choice done entry bounds selected rfl unlock size ok
  exact ⟨w, y, b, d, z, r, done, choice, back, built, copy, route, ok,
    (route.receiver copy built back choice done ok).1, atCall, atCall.code size, atCall.digest size,
    atCall.agrees ordered selected spent unlock locking size same⟩

/-- Within the block weight limit, both original scripts and the
signing digest come from the same selected transaction. -/
theorem xLegacyDigest_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) :
    XLegacyDigest tx i input hash signature key (scriptCheck .none coins i tx) :=
  xLegacyDigest (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
