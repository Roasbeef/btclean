import BtcLean.Impl.ISA.Spend.KeyHashSigningModes
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningExecute
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningExecute

/-!
  # Both flagged btcd returns for missing-output SINGLE

  Once the key hash matches and DERSIG is clear, a parser error returns
  false. After a successful parse, SINGLE with no matching output checks
  the exceptional digest. The other modes reach the script filter.

  Checked claims:
  * Both linked callers retire Execute with the selected Script verdict
    on parser failure and on either exceptional signature result.
  * All parser, allocator and verifier scratch choices stay independent.
  * The weighted spend retains the witness, key hash and DERSIG branches.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- For a matched key hash with DERSIG clear the same handler and
removal call supply the final public verdict for missing-output SINGLE.
Other successful parses retain their measured signing entry and cut. -/
def SigningExecution (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let verdict := scriptCheck flags coins i tx
  SigningThroughAt flags coins i tx input coin hash signature key
    (fun m method => RV64.EngineWitness.WithWitness.SigningExecuted
      m flags tx i sig hash signature key method verdict)
    (fun m method => X86.EngineWitness.WithWitness.SigningExecuted
      m flags tx i sig hash signature key method verdict)

/-- Every missing-output SINGLE signing response reaches the measured
Execute return. The parser error branch keeps its original false return. -/
theorem SigningModes.execute
    (path : SigningModes flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    SigningExecution flags coins i tx input coin hash signature key := by
  obtain ⟨off, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := id path
  refine ⟨off, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, signing⟩ :=
    checks rl rr xl xr
  have last : signature.data.getLast? = some method :=
    List.getLast?_eq_some_iff.mpr ⟨_, enc.payload⟩
  refine ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests,
    ?_⟩
  constructor
  · apply signing.rvPath.continueWith
    rintro u ⟨s, y, f, h, j, k, result, choice, back, route, success, terminal⟩
    refine ⟨s, y, f, h, j, k, result, choice, back, route, ?_, terminal⟩
    intro good
    obtain ⟨next, removal, scan⟩ := success good
    refine ⟨next, removal, scan.continueWith ?_⟩
    rintro _ _ done ⟨callee, entry, mode⟩
    exact ⟨callee, entry, removal.execute route back choice result parser.rvCall calls.rvCall
      check.rvPath run.rvPath run.rvCaller seq good done entry size last mode rule⟩
  apply signing.xPath.continueWith
  rintro u ⟨s, y, f, h, j, k, result, choice, back, route, success, terminal⟩
  refine ⟨s, y, f, h, j, k, result, choice, back, route, ?_, terminal⟩
  intro good
  obtain ⟨next, removal, scan⟩ := success good
  refine ⟨next, removal, scan.continueWithFrame ?_⟩
  rintro _ _ done frame ⟨callee, entry, mode⟩
  exact ⟨callee, entry, removal.execute route back choice result parser.xCall calls.xCall
    check.xPath run.xPath run.xCaller seq good done frame entry size last mode rule⟩

/-- A weighted two-push spend takes its measured witness and key hash
branches. With DERSIG clear, every matching missing-output SINGLE
spend returns its Script verdict on RV64 and x86-64. -/
theorem signing_execute_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      if flags.derSig then EncodingDecision flags coins i tx input coin hash signature key
      else SigningExecution flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  have branches := signing_modes_of_weight weight member ordered selected spent seq pk size combo
  split_ifs at branches ⊢
  · exact branches
  · exact branches
  · exact branches.execute seq pk size
  exact branches

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
