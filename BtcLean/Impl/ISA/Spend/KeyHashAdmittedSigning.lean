import BtcLean.Impl.ISA.Spend.KeyHashAdmittedExecute

/-!
  # Selected btcd signing paths for every admitted signature encoding

  Both binaries use their original engine from NewEngine through the
  signature decision. The actual encoding rule can be disabled or it
  can accept a strict body. A nonempty witness under WITNESS still
  takes the earlier checked public constructor return.

  Checked claims:
  * The key, body, hash mode and flags originate at the selected input.
  * All parse failures and missing-output SINGLE outcomes reach the
    original callers and return the Script verdict.
  * Ordinary successful parses reach the measured script filter.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {flags : Flags} {i : Nat} {input : TxIn} {hash : List UInt8} {signature key : Token}
  {tx : Tx} {coins : List Coin} {coin : Coin} {block : BtcLean.Block}

/-- A matching admissible spend reaches the original key call and the
given signing continuation on both architectures. Each earlier scratch
choice remains independent of later service replies. -/
def AdmittedThrough (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (rvAfter : Memory → UInt8 → Btcd.RiscV.State → Btcd.RiscV.State → Btcd.RiscV.State → Prop)
    (xAfter : Memory → UInt8 → X86.State → X86.State → X86.State → X86.State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  Interpreter.checkSignatureEncoding flags signature.data = .ok () ∧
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
              ∃ c d, AdmittedKey mr mx flags tx.body i signature key method p q a b c d ∧
                SigningReachedAt mr mx flags tx.body i sig hash signature key method p q c d
                  rf xf (scriptCheck flags coins i tx) (rvAfter mr method rf) (xAfter mx method xf)

/-- Every measured signing path returns through Execute on an unmatched
SINGLE index and otherwise reaches its actual script filter. -/
def AdmittedSigning (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let verdict := scriptCheck flags coins i tx
  AdmittedThrough flags coins i tx input coin hash signature key
    (fun m method => RV64.EngineWitness.WithWitness.SigningExecuted
      m flags tx i sig hash signature key method verdict)
    (fun m method => X86.EngineWitness.WithWitness.SigningExecuted
      m flags tx i sig hash signature key method verdict)

/-- The selected transaction and both signing branches use the signature
and key that passed the two actual encoding calls. -/
theorem EncodingDecision.admitted
    (path : EncodingDecision flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (valid : flags.derSig = true → Der.isStrict signature.data.dropLast = true) :
    AdmittedSigning flags coins i tx input coin hash signature key := by
  have rule : scriptCheck flags coins i tx =
      keyHashSignature tx i hash signature.data key.data := by
    have allowed : (!flags.derSig || Der.isStrict signature.data.dropLast) = true := by
      cases bit : flags.derSig
      · rfl
      exact valid bit
    rw [path.1, allowed, Bool.and_true]
  have pass := keyHash_encoding flags (List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1)
  have ok : Interpreter.checkSignatureEncoding flags signature.data = .ok () := by
    rw [pass]
    cases bit : flags.derSig
    · rfl
    rw [valid bit]
    rfl
  have fail := path.failedParse
  obtain ⟨_, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  refine ⟨ok, rule, fail, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digest, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digest, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, branch⟩ :=
    checks rl rr xl xr
  obtain ⟨c, d, requests⟩ := enc.admitted parser calls seq valid branch
  refine ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, enc, c, d, requests, ?_⟩
  rw [rule]
  exact requests.execute enc parser calls check run seq size

/-- Both matching-key btcd binaries take the earlier witness rejection or
reach the selected signing path for every encoding accepted by Script. -/
theorem signing_admitted_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (combo : flags.witness = true → flags.p2sh = true)
    (valid : flags.derSig = true → Der.isStrict signature.data.dropLast = true) :
    if flags.witness = true ∧ tx.inputWitness i ≠ [] then
      UnexpectedWitness.Agreement flags coins i tx input coin
    else AdmittedSigning flags coins i tx input coin hash signature key := by
  have branches := encoding_of_weight weight member ordered selected spent seq pk size combo
  split
  · rename_i unexpected
    rw [ite_eq_left unexpected] at branches
    exact branches
  rename_i ordinary
  rw [ite_eq_right ordinary, ite_eq_left same] at branches
  exact branches.admitted seq pk size valid

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
