import BtcLean.Impl.ISA.Spend.KeyHashSigningCall

/-!
  # The selected flagged spend through the btcd signing calls

  The original transaction and coins determine the witness and key
  hash branches. Without DERSIG the parser responses either return
  the error through Execute or reach the linked signing entries with
  the original final byte and the independent signing script.

  Checked claims:
  * Every parser error retains both real public returns.
  * Every successful parse reaches both original calcSignatureHash calls.
  * The same selected spend and method can be used at either next step.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- The continuation for each successful parse starts in the actual
hash callee. Every hash, comparison, parser, classifier and removal
scratch choice is still independent of the others. -/
def SigningThroughAt (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (rvAfter : Memory → UInt8 → Btcd.RiscV.State → Btcd.RiscV.State → Btcd.RiscV.State → Prop)
    (xAfter : Memory → UInt8 → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  flags.derSig = false ∧
  scriptCheck flags coins i tx = keyHashSignature tx i hash signature.data key.data ∧
  (keyParses key.data = false ∨ signatureParses signature.data.dropLast = false →
    scriptCheck flags coins i tx = false) ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Observed mr mx flags tx.body i rv x ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash signature key rv x r g ∧
    ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
      DigestReached mr mx flags tx.body i sig hash signature key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ∀ rl rr xl xr, ∃ rf xf,
        CheckReached mr mx flags tx.body i sig hash signature key rv x z w rl rr xl xr rf xf ∧
        ∃ t v, VerifierReached mr mx flags tx.body i sig signature key rf xf t v ∧
          ∃ p q, ParserReached mr mx flags tx.body i signature key t v p q ∧
            ∃ method a b, EncodingReached mr mx flags tx.body i signature key p q method a b ∧
              ∃ c d, KeyParserReached mr mx flags tx.body i signature key method p q a b c d ∧
                SigningReachedAt mr mx flags tx.body i sig hash signature key method p q c d
                  rf xf (scriptCheck flags coins i tx) (rvAfter mr method rf) (xAfter mx method xf)

/-- The measured hash entry alone suffices for the mode test. -/
def SigningThrough (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (rvAfter : Memory → UInt8 → Btcd.RiscV.State → Prop)
    (xAfter : Memory → UInt8 → X86.State → Prop) : Prop :=
  SigningThroughAt flags coins i tx input coin hash signature key
    (fun m k _ _ => rvAfter m k) (fun m k _ _ _ => xAfter m k)

/-- The measured hash callees retain the caller's original flags,
input index and transaction header. -/
def SigningDecision (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  SigningThrough flags coins i tx input coin hash signature key
    (fun m _ u => ConstructorView m u.mem flags i)
    (fun m _ v => ConstructorView m v.mem flags i)

/-- Extensions of the signing paths can use the same linked images,
selected transaction and original hash byte as their actual caller. -/
theorem SigningThrough.advance
    {rvBefore rvAfter : Memory → UInt8 → Btcd.RiscV.State → Prop}
    {xBefore xAfter : Memory → UInt8 → X86.State → Prop}
    (path : SigningThrough flags coins i tx input coin hash signature key rvBefore xBefore)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (rvStep : ∀ {m method j t u},
      ConstructorCaller m tx.body i input input.scriptSig.code.val (payToPubKeyHashScript hash)
        RV64.EngineWitness.WithWitness.segments →
      signature.data.getLast? = some method →
      RV64.EngineWitness.KeyHash.LegacyHashAt m tx.body i hash signature.data method j t u →
      rvBefore m method u → rvAfter m method u)
    (xStep : ∀ {m method j t u},
      ConstructorCaller m tx.body i input input.scriptSig.code.val (payToPubKeyHashScript hash)
        X86.EngineWitness.WithWitness.segments →
      signature.data.getLast? = some method →
      X86.EngineWitness.KeyHash.LegacyHashAt m tx.body i hash signature.data method j t u →
      xBefore m method u → xAfter m method u) :
    SigningThrough flags coins i tx input coin hash signature key rvAfter xAfter := by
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
    SigningReached.advance signing ?_ ?_⟩
  · exact fun entry rest => rvStep run.rvCaller last entry rest
  exact fun entry rest => xStep run.xCaller last entry rest

/-- Both targets execute the removal and hash call for every successful
parse. Every failing parse still returns the independent Script verdict. -/
theorem VerifierDecision.sign
    (path : VerifierDecision flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    SigningDecision flags coins i tx input coin hash signature key := by
  obtain ⟨off, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := id path
  refine ⟨off, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, replies⟩ :=
    checks rl rr xl xr
  have removal := replies.remove parser calls check run seq size
  exact ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests,
    removal.sign parser calls run seq size⟩

/-- Each selected two-push spend reaches its measured witness, key hash
or encoding branch. Without DERSIG the matched branch reaches the real
parse-error returns or the two calls with the computed signing script. -/
theorem signing_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else if Hash160.hash160 key.data = hash then
      if flags.derSig then EncodingDecision flags coins i tx input coin hash signature key
      else SigningDecision flags coins i tx input coin hash signature key
    else MismatchAgreement flags coins i tx input coin hash signature key := by
  have branches := verifier_of_weight weight member ordered selected spent seq pk size combo
  split_ifs at branches ⊢
  · exact branches
  · exact branches
  · exact branches.sign seq pk size
  exact branches

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
