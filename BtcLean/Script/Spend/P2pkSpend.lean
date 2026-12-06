import BtcLean.Script.Spend.EcdsaScripts
import BtcLean.Script.Spend.ScriptCheck

/-!
  # Completeness of the P2PK spend

  A pay-to-pubkey output `<pubkey> OP_CHECKSIG`, for a SEC1 public key of
  `d·G`, is spent by the scriptSig `<sig || hashType>`. This module shows
  that a signature made with `Ecdsa.sign d k` over the legacy signature hash
  of the input, with the scriptPubKey as script code, passes `scriptCheck`
  under every set of consensus flags.

  The flag analysis is that of P2PKH (`P2pkhSpend`): DERSIG holds because
  `Der.encode` is strict DER; under WITNESS the input's witness must be
  empty, since the scriptPubKey is not a witness program; P2SH, NULLDUMMY,
  the lock-time flags and TAPROOT change nothing. Legacy `FindAndDelete`
  removes nothing: the push of the key is the only token of the
  scriptPubKey the push of a signature could match, and a DER signature
  (first byte `0x30`) is never a SEC1 key (first byte `0x02` to `0x07`), so
  unlike P2PKH no hypothesis about the signature bytes is needed.

  Checked claims:
  * `verifyScript_payToPubKey`: for a nonce in `[1, n-1]`, a public key that
    parses to `d·G`, and a signature from `Ecdsa.sign d k` over the legacy
    signature hash with the scriptPubKey as script code, the scriptSig
    `<sig || hashType>` spends `<pubkey> OP_CHECKSIG` under every flag set,
    given an empty witness under WITNESS.
  * `scriptCheck_payToPubKey`: the same spend passes `scriptCheck`.
  * `scriptCheck_payToPubKey_compressed`,
    `scriptCheck_payToPubKey_uncompressed`: the same for the compressed and
    uncompressed SEC1 encodings of `d·G`, with `d` in `[1, n-1]`.
-/

namespace BtcLean.Script

open Interpreter BtcLean.Secp256k1

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, take the P2PK scriptPubKey `<pubkey> OP_CHECKSIG` and the signature
`sig = Der.encode r s ++ [hashType]`, where `(r, s)` is `Ecdsa.sign d k` of
the legacy signature hash of the input for `hashType` with the scriptPubKey
as script code. Under every flag set, the scriptSig that pushes `sig` spends
the scriptPubKey, provided the witness is empty when WITNESS is set. -/
theorem verifyScript_payToPubKey (flags : Flags) (ctx : SpendContext) {d k r s : Nat}
    {hashType : UInt8} {pubkey : List UInt8} {witness : List (List UInt8)}
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy (pushEncoding pubkey ++ [0xac]) ctx.tx
      ctx.index hashType.toUInt32).bytes) = some (r, s))
    (hwitness : flags.witness = true → witness = []) :
    verifyScript flags ctx (pushEncoding (Der.encode r s ++ [hashType]))
      (pushEncoding pubkey ++ [0xac]) witness = .ok () := by
  obtain ⟨-, hrn, -, hsn⟩ := Ecdsa.sign_lt hsign
  have hsigLen := encode_append_length_le hrn hsn hashType
  have hpkLen' := parseSec1_length hpk
  have hpkLen : pubkey.length ≤ 75 := by omega
  rw [verifyScript_eq_verifyLegacy flags ctx (witnessProgram?_payToPubKeyScript hpkLen')
    (isPayToScriptHash_payToPubKeyScript hpkLen') hwitness]
  have hsig : eval flags .base (ctx.signatureChecker none none) 0
      (pushEncoding (Der.encode r s ++ [hashType])) [] = .ok [Der.encode r s ++ [hashType]] := by
    have := eval_pushes (flags := flags) (sigVersion := .base)
      (checker := ctx.signatureChecker none none) (validationWeight := 0)
      [Der.encode r s ++ [hashType]] []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; omega)
      (by simp) (by simp)
    simpa using this
  have hcheck : (ctx.signatureChecker none none).checkEcdsa (Der.encode r s ++ [hashType]) pubkey
      (ecdsaScriptCode .base (pushEncoding pubkey ++ [0xac]) (Der.encode r s ++ [hashType]))
      .base = true := by
    have hne : Der.encode r s ++ [hashType] ≠ pubkey := encode_append_ne_of_parseSec1 hpk
    simp only [ecdsaScriptCode, ite_true, findAndDelete_payToPubKeyScript hpkLen (by omega) hne]
    exact ctx.checkEcdsa_encode_sign (sigVersion := .base) hk0 hkn hpk rfl hsign
  rw [verifyLegacy_eq_ok_iff]
  refine ⟨_, [1], [], hsig, ?_, rfl⟩
  rw [eval_payToPubKeyScript (by decide) _ [] hpkLen (by simp)
    (checkSignatureEncoding_encode flags hrn hsn hashType), hcheck]
  rfl

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when: the coin's scriptPubKey is
`<pubkey> OP_CHECKSIG`; the input's scriptSig is the push of
`sig = Der.encode r s ++ [hashType]`, where `(r, s)` is `Ecdsa.sign d k` of
the legacy signature hash of the input for `hashType` with the scriptPubKey
as script code; and the input's witness is empty when WITNESS is set. -/
theorem scriptCheck_payToPubKey (flags : Flags) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8} {pubkey : List UInt8}
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = pushEncoding pubkey ++ [0xac])
    (hscriptSig : input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]))
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy (pushEncoding pubkey ++ [0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey,
    verifyScript_payToPubKey flags ⟨coins.map Coin.output, i, tx⟩ hk0 hkn hpk hsign hwitness]
  rfl

/-- For a private key `d` and a nonce `k` in `[1, n-1]`, the P2PK spend with
the compressed SEC1 encoding of `d·G` as public key passes `scriptCheck`
under every flag set, on the hypotheses of `scriptCheck_payToPubKey`. -/
theorem scriptCheck_payToPubKey_compressed (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k) (hkn : k < groupOrder)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      pushEncoding (serializeCompressed (Point.smul d Point.generator)) ++ [0xac])
    (hscriptSig : input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]))
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy
      (pushEncoding (serializeCompressed (Point.smul d Point.generator)) ++ [0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_payToPubKey flags hk0 hkn (parseSec1_serializeCompressed_smul hd0 hdn) hlen hinput
    hcoin hscriptPubKey hscriptSig hwitness hsign

/-- For a private key `d` and a nonce `k` in `[1, n-1]`, the P2PK spend with
the uncompressed SEC1 encoding of `d·G` as public key passes `scriptCheck`
under every flag set, on the hypotheses of `scriptCheck_payToPubKey`. -/
theorem scriptCheck_payToPubKey_uncompressed (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k) (hkn : k < groupOrder)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      pushEncoding (serializeUncompressed (Point.smul d Point.generator)) ++ [0xac])
    (hscriptSig : input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]))
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy
      (pushEncoding (serializeUncompressed (Point.smul d Point.generator)) ++ [0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_payToPubKey flags hk0 hkn (parseSec1_serializeUncompressed_smul hd0 hdn) hlen
    hinput hcoin hscriptPubKey hscriptSig hwitness hsign

end BtcLean.Script
