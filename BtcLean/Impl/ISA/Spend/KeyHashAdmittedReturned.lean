import BtcLean.Impl.ISA.Spend.KeyHashAdmittedSigning
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningReturned
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningReturned

/-!
  # Public btcd returns for admitted two-push key-hash spends

  Both targets retain the original constructor word. Matching-key
  spends continue through the actual parser and verifier calls, with
  every ordinary signing mode and the missing-output SINGLE branch.

  Checked claims:
  * Every admitted encoding reaches its public result on both targets.
  * The result is Script's verdict for the original selected input.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {flags : Flags} {i : Nat} {input : TxIn} {hash : List UInt8} {signature key : Token}
  {tx : Tx} {coins : List Coin} {coin : Coin} {block : BtcLean.Block}

/-- The admitted signature path returns through Execute for every
method byte. Both implementations use the same selected input and
the same independent Script verdict. -/
def AdmittedExecuted (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let verdict := scriptCheck flags coins i tx
  AdmittedThrough flags coins i tx input coin hash signature key
    (fun m method => RV64.EngineWitness.WithWitness.SigningReturned
      m flags tx i sig hash signature key method verdict)
    (fun m method => X86.EngineWitness.WithWitness.SigningReturned
      m flags tx i sig hash signature key method verdict)

/-- The measured signing calls complete under the actual consensus
word on both architectures, retaining all earlier scratch choices. -/
theorem AdmittedSigning.returned
    (path : AdmittedSigning flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    AdmittedExecuted flags coins i tx input coin hash signature key := by
  obtain ⟨ok, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  refine ⟨ok, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, signing⟩ :=
    checks rl rr xl xr
  refine ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, ?_⟩
  have last : signature.data.getLast? = some method :=
    List.getLast?_eq_some_iff.mpr ⟨_, enc.payload⟩
  constructor
  · apply signing.rvPath.continueWith
    rintro u ⟨s, y, f, h, j, k, result, choice, back, route, success, terminal⟩
    refine ⟨s, y, f, h, j, k, result, choice, back, route, ?_, terminal⟩
    intro good
    obtain ⟨next, removal, scan⟩ := success good
    refine ⟨next, removal, scan.continueWith ?_⟩
    rintro _ _ done ⟨callee, entry, mode⟩
    exact ⟨callee, entry, removal.returned route back choice result parser.rvCall calls.rvCall
      check.rvPath run.rvPath run.rvCaller seq good done entry size last rule mode⟩
  apply signing.xPath.continueWith
  rintro u ⟨s, y, f, h, j, k, result, choice, back, route, success, terminal⟩
  refine ⟨s, y, f, h, j, k, result, choice, back, route, ?_, terminal⟩
  intro good
  obtain ⟨next, removal, scan⟩ := success good
  refine ⟨next, removal, scan.continueWithFrame ?_⟩
  rintro _ _ done frame ⟨callee, entry, mode⟩
  exact ⟨callee, entry, removal.returned route back choice result parser.xCall calls.xCall
    check.xPath run.xPath run.xCaller seq good done frame entry size last rule mode⟩

/-- Every matching-key two-push spend with an admitted encoding
returns the Script verdict on both btcd binaries, including the
earlier constructor rejection for an unexpected witness. -/
theorem admitted_execute_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (combo : flags.witness = true → flags.p2sh = true)
    (valid : flags.derSig = true → Der.isStrict signature.data.dropLast = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else AdmittedExecuted flags coins i tx input coin hash signature key := by
  have branches := signing_admitted_of_weight weight member ordered selected spent seq pk size
    same combo valid
  split
  · rename_i unexpected
    rw [ite_eq_left unexpected] at branches
    exact branches
  rename_i ordinary
  rw [ite_eq_right ordinary] at branches
  exact branches.returned seq pk size

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
