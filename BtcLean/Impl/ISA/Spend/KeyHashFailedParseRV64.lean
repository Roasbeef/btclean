import BtcLean.Impl.ISA.Spend.KeyHashFailedParse
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRejected

/-!
  # Failed P2PKH parsing on the selected RV64 btcd execution

  The input index and two scripts come from the same caller as the
  transaction fields at the parser. The final nil test reads x10 after
  the public RET. The linked path uses the existing Go services and the
  modeled hash and parsing primitives with independent scratch choices.

  Checked claims:
  * A failed key or signature parse forces the non-nil interface branch.
  * The returned error 10 agrees with the independent Script verdict.
  * The block weight bound supplies the caller layout limits.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (CheckedStep fetch)
open BtcLean.Impl.ISA.RV64.Execute (ViaErrors PushReturned)
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

/-- The selected constructor and both parser paths reach the non-nil
error branch for every scratch choice. Execute returns error 10 and
its own nil test yields the stated verdict. -/
def RVParseRejects (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (verdict : Bool) : Prop :=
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
      Parsed t out method signature key fun v => ∃ w y b d z r,
        ParseReturned t v w method signature key ∧ VerifierSelected t w y ∧
        VerifierRecord t w y b ∧ Constructed b d ∧ Copied signature d z ∧
        Routed z r ∧ z.regs 13 ≠ 0 ∧ IssueCall z r ∧
        ∀ scratch temp, ∃ q c p e f result before final, FreshIssue scratch r q ∧
          ClassifyCall q c ∧ ClassAnswer temp c p ∧ Skipped signature p e ∧
          SigStep m i sig hash a e f result ∧
          ViaErrors permissions (prior 5) (prior 5) respond result before ∧
          (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before final ∧
          PushReturned live m old (window 0) 0x5000 0x6000 0 false final ∧
          (final.regs 10 == 0) = verdict

/-- With a matching key hash and a failed parse, the checked
interface test bypasses the verifier. The public result is false. -/
theorem rvParseRejects (bounds : TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false) :
    RVParseRejects tx i input hash signature key false := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have ok := (verifierInstalled valid fit unlock size input).1
  refine ⟨⟨DigestLayout.entryIn ok valid fit, rfl, rfl, SplitFixture.unlockingIn ok⟩,
    rfl, rfl, rfl, rfl, SplitFixture.lockingIn ok, ?_⟩
  apply CheckSigThroughIn.continueWith (verifierRejected bounds selected rfl unlock size same)
  rintro _ a _ _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, done, y, choice, b, back, d, built, z, copy, r, route, classed⟩
  have bad : z.regs 13 ≠ 0 := by
    intro nil
    obtain ⟨pub, der⟩ := classed.1.mp nil
    rcases failed with no | no
    · exact Bool.false_ne_true (no.symm.trans pub)
    exact Bool.false_ne_true (no.symm.trans der)
  have post := classed.2
  rw [ite_eq_right bad] at post
  refine ⟨w, y, b, d, z, r, done, choice, back, built, copy, route, bad,
    post.1, fun scratch temp => ?_⟩
  obtain ⟨q, c, p, e, fresh, site, answer, skip, f, result, step,
    before, final, via, ret, last, rejected⟩ := post.2.2 scratch temp
  exact ⟨q, c, p, e, f, result, before, final, fresh, site, answer, skip, step,
    via, ret, last, rejected, rejected.2.2.2.2.2.2⟩

/-- The same selected input and spent coin give a false Script verdict
and a matching RV64 Execute observation after either failed parse. -/
theorem rvParseReject (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false) :
    scriptCheck .none coins i tx = false ∧
      RVParseRejects tx i input hash signature key (scriptCheck .none coins i tx) := by
  have verdict := scriptCheck_failedParse ordered selected spent unlock locking size failed
  refine ⟨verdict, ?_⟩
  rw [verdict]
  exact rvParseRejects bounds selected unlock size same failed

/-- Block weight supplies the layout bounds for the same rejected
input and linked return. -/
theorem rvParseReject_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (failed : keyParses key.data = false ∨ signatureParses signature.data.dropLast = false) :
    scriptCheck .none coins i tx = false ∧
      RVParseRejects tx i input hash signature key (scriptCheck .none coins i tx) :=
  rvParseReject (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same failed

end BtcLean.Impl.ISA.Spend.KeyHashFixture
