import RattlePublicEncoding

/-!
  # The public DER rejection of a selected P2PKH input

  A matching key and ordinary witness route lead to the encoding
  checker. Its physical request and return use Rattle. The enclosing
  callers use btclean's linked semantics and the existing services.

  Checked claims:
  * For a classified signature under DERSIG, Script rejects.
  * The same selected input reaches Execute's caller with that error.
    Its nil test agrees with Script for every admitted service response.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean (TxIn Tx Coin)
open BtcLean.Script (Token scriptCheck payToPubKeyHashScript)
open BtcLean.Impl.ISA.Spend (PushSequence DerFailure)
open BtcLean.Impl.ISA.Spend.FlaggedConstructors
  (ParserReached VerifierReached Returned ShaReached DigestReached CheckReached)
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness (installed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : BtcLean.Script.Flags} {fault : DerFailure}

/-- The selected btcd callers reach the Rattle encoding check, and the
linked x86 continuation returns the classified error and Script verdict. -/
def SelectedPublic (flags : BtcLean.Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token)
    (fault : DerFailure) : Prop :=
  let sig := input.scriptSig.code.val
  scriptCheck flags coins i tx = false ∧ DerFailure.classify signature.data = some fault ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Spend.FlaggedConstructors.Observed mr mx flags tx.body i rv x ∧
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
            ∃ method a b, PairedEncoding mr mx flags tx.body i signature key p q method a b ∧
              PublicEncoding mx flags i signature key method xf q b fault
                (scriptCheck flags coins i tx)

/-- The selected service and classifier determine the public rejection
with no new assumptions on installed images or service responses. -/
theorem SelectedService.execute
    (path : SelectedService flags coins i tx input coin hash signature key)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (on : flags.derSig = true) (classified : DerFailure.classify signature.data = some fault) :
    SelectedPublic flags coins i tx input coin hash signature key fault := by
  obtain ⟨rule, mr, mx, rv, x, r, g, run, observed, seen, sha, hashes⟩ := path
  have ne := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  have fails := (classified_der ne on classified).1
  have verdict : scriptCheck flags coins i tx = false := by
    rw [rule]
    simp [on, fails]
  refine ⟨verdict, classified, mr, mx, rv, x, r, g, run, observed, seen, sha, ?_⟩
  have caller := run.xCaller.loader
  have fit := caller.bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have images := (installed caller.valid fit caller.sigSmall caller.pkSmall run.xCaller.installed).1
  have digest := run.digestImages.2
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, hashed, checks⟩ := hashes r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, hashed, ?_⟩
  intro rl rr xl xr
  obtain ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, paired, served⟩ :=
    checks rl rr xl xr
  refine ⟨rf, xf, check, t, v, calls, p, q, parser, method, a, b, paired, ?_⟩
  rw [verdict]
  exact served.execute check.xPath calls.xCall parser.xCall paired.1.xCall images digest on classified

/-- On the matching ordinary branch of a selected two-push P2PKH input,
a classified DERSIG failure reaches Execute's caller with the same typed
error as the Rattle checker and the same Boolean as Script. -/
theorem btcd_der_public_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (ordinary : ¬(flags.witness = true ∧ tx.inputWitness i ≠ []))
    (matched : BtcLean.Hash160.hash160 key.data = hash)
    (on : flags.derSig = true) (classified : DerFailure.classify signature.data = some fault) :
    SelectedPublic flags coins i tx input coin hash signature key fault := by
  have branches := btcd_service_of_weight weight member ordered selected spent seq pk size combo
  rw [ite_eq_right ordinary, ite_eq_left matched] at branches
  exact branches.execute seq on classified

/-- A non-strict body determines a single fault on the original
signature for every admitted processor and service choice. -/
theorem btcd_der_failure_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (ordinary : ¬(flags.witness = true ∧ tx.inputWitness i ≠ []))
    (matched : BtcLean.Hash160.hash160 key.data = hash)
    (on : flags.derSig = true)
    (bad : BtcLean.Secp256k1.Der.isStrict signature.data.dropLast = false) :
    ∃ fault, DerFailure.classify signature.data = some fault ∧
      SelectedPublic flags coins i tx input coin hash signature key fault := by
  have ne := List.ne_nil_of_length_pos (seq.bounds signature (by simp)).1
  cases chosen : DerFailure.classify signature.data with
  | none =>
    have pass := (DerFailure.classify_none_iff_strict ne).mp chosen
    rw [bad] at pass
    contradiction
  | some fault =>
    exact ⟨fault, rfl, btcd_der_public_of_weight weight member ordered selected spent seq pk size
      combo ordinary matched on chosen⟩

#assert_axioms SelectedService.execute
#assert_axioms btcd_der_public_of_weight
#assert_axioms btcd_der_failure_of_weight

end BtcLean.Impl.ISA.X86.Rattle
