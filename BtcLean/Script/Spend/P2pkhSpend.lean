import BtcLean.Script.Spend.EcdsaScripts
import BtcLean.Script.Spend.ScriptCheck

/-!
  # Completeness of the P2PKH spend

  A pay-to-pubkey-hash output `OP_DUP OP_HASH160 <h> OP_EQUALVERIFY
  OP_CHECKSIG`, where `h` is the HASH160 of a SEC1 public key for `d·G`, is
  spent by the scriptSig `<sig || hashType> <pubkey>`. This module shows that
  a signature made with `Ecdsa.sign d k` over the legacy signature hash of
  the input, with the scriptPubKey as script code, passes `scriptCheck`, the
  per-input judgment `connectBlockScriptsRule` applies, under every set of
  consensus flags.

  What each consensus flag needs:

  * DERSIG: `Der.encode r s` is strict DER (`Der.isStrict_encode`), so the
    BIP66 rule passes (`checkSignatureEncoding_encode`).
  * WITNESS: the scriptPubKey is not a witness program, so Core requires the
    input's witness to be empty (`WITNESS_UNEXPECTED`). The theorem takes
    this as a hypothesis under WITNESS only.
  * P2SH: the 25-byte scriptPubKey is not P2SH, so the flag changes nothing.
  * NULLDUMMY, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY, TAPROOT: the scripts
    use none of the opcodes or spend modes they govern.

  LOW_S, STRICTENC, NULLFAIL and WITNESS_PUBKEYTYPE are policy; they are not
  in `Flags`, and the consensus verifier normalises `s` to low-S itself, so
  the signature `Ecdsa.sign` returns needs no normalisation.

  One hypothesis is about the signature bytes: legacy `OP_CHECKSIG` removes
  every token-aligned push of the signature from the script code before
  hashing (`FindAndDelete`). The only token of the scriptPubKey such a push
  can match is the push of `h`, and it matches exactly when the signature
  is `h`. The theorem assumes the signature is not `h`: if it were, Core
  would hash the scriptPubKey with `h` removed and the signature, made over
  the whole scriptPubKey, would not verify. The script contains no
  `OP_CODESEPARATOR` that executes (the byte `0xab` can appear only inside
  the push of `h`), so the script code is the whole scriptPubKey.

  The legacy signature hash is total: when SIGHASH_SINGLE names an input
  with no output of the same index, `Sighash.legacy` is the constant
  `Sighash.one` (`Sighash.legacy_single_bug`), and a signature over it
  passes like any other. The theorem signs whatever `Sighash.legacy`
  returns, so that case needs no separate hypothesis.

  Checked claims:
  * `payToPubKeyHashScript_eq`: the P2PKH scriptPubKey bytes are the key-hash
    script P2WPKH runs.
  * `verifyScript_payToPubKeyHash`: for a nonce in `[1, n-1]`, a public key
    that parses to `d·G`, and a signature from `Ecdsa.sign d k` over the
    legacy signature hash with the scriptPubKey as script code, the scriptSig
    `<sig || hashType> <pubkey>` spends the P2PKH scriptPubKey under every
    flag set, given an empty witness under WITNESS and a signature that is
    not the key hash.
  * `scriptCheck_payToPubKeyHash`: the same spend passes `scriptCheck`.
  * `scriptCheck_payToPubKeyHash_compressed`,
    `scriptCheck_payToPubKeyHash_uncompressed`: the same for the compressed
    and uncompressed SEC1 encodings of `d·G`, with `d` in `[1, n-1]`.
-/

namespace BtcLean.Script

open Interpreter BtcLean.Secp256k1

/-- The P2PKH scriptPubKey for a 20-byte key hash, written out byte by byte,
is the key-hash script the P2WPKH program also runs. -/
theorem payToPubKeyHashScript_eq {h : List UInt8} (hh : h.length = 20) :
    [0x76, 0xa9, 0x14] ++ h ++ [0x88, 0xac] = payToWitnessKeyHashScript h := by
  simp [payToWitnessKeyHashScript, pushEncoding_of_length_le (show h.length ≤ 75 by omega), hh]

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, take the P2PKH scriptPubKey `OP_DUP OP_HASH160 <HASH160(pubkey)>
OP_EQUALVERIFY OP_CHECKSIG` and the signature `sig = Der.encode r s ++
[hashType]`, where `(r, s)` is `Ecdsa.sign d k` of the legacy signature hash
of the input for `hashType` with the scriptPubKey as script code. Under every
flag set, the scriptSig made of the pushes of `sig` and `pubkey` spends the
scriptPubKey, provided the witness is empty when WITNESS is set and `sig` is
not the key hash. -/
theorem verifyScript_payToPubKeyHash (flags : Flags) (ctx : SpendContext) {d k r s : Nat}
    {hashType : UInt8} {pubkey : List UInt8} {witness : List (List UInt8)}
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) ctx.tx ctx.index
      hashType.toUInt32).bytes) = some (r, s))
    (hne : Der.encode r s ++ [hashType] ≠ Hash160.hash160 pubkey)
    (hwitness : flags.witness = true → witness = []) :
    verifyScript flags ctx
      (pushEncoding (Der.encode r s ++ [hashType]) ++ pushEncoding pubkey)
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) witness = .ok () := by
  obtain ⟨-, hrn, -, hsn⟩ := Ecdsa.sign_lt hsign
  have hh := Hash160.hash160_length pubkey
  have hsigLen := encode_append_length_le hrn hsn hashType
  have hpkLen : pubkey.length ≤ 75 := by rcases parseSec1_length hpk with h | h <;> omega
  rw [payToPubKeyHashScript_eq hh] at hsign ⊢
  rw [verifyScript_eq_verifyLegacy flags ctx (witnessProgram?_keyHashScript _)
    (isPayToScriptHash_keyHashScript hh) hwitness]
  have hsig : eval flags .base (ctx.signatureChecker none none) 0
      (pushEncoding (Der.encode r s ++ [hashType]) ++ pushEncoding pubkey) [] =
      .ok [pubkey, Der.encode r s ++ [hashType]] := by
    have := eval_pushes (flags := flags) (sigVersion := .base)
      (checker := ctx.signatureChecker none none) (validationWeight := 0)
      [Der.encode r s ++ [hashType], pubkey] []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> omega)
      (by simp) (by simp)
    simpa using this
  have hcheck : (ctx.signatureChecker none none).checkEcdsa (Der.encode r s ++ [hashType]) pubkey
      (ecdsaScriptCode .base (payToWitnessKeyHashScript (Hash160.hash160 pubkey))
        (Der.encode r s ++ [hashType])) .base = true := by
    simp only [ecdsaScriptCode, ite_true, findAndDelete_keyHashScript hh (by omega) hne]
    exact ctx.checkEcdsa_encode_sign (sigVersion := .base) hk0 hkn hpk rfl hsign
  rw [verifyLegacy_eq_ok_iff]
  refine ⟨_, [1], [], hsig, ?_, rfl⟩
  rw [eval_keyHashScript (by decide) _ [] hh rfl (by simp)
    (checkSignatureEncoding_encode flags hrn hsn hashType), hcheck]
  rfl

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when: the coin's scriptPubKey is
`OP_DUP OP_HASH160 <HASH160(pubkey)> OP_EQUALVERIFY OP_CHECKSIG`; the input's
scriptSig is the push of `sig = Der.encode r s ++ [hashType]` followed by the
push of `pubkey`, where `(r, s)` is `Ecdsa.sign d k` of the legacy signature
hash of the input for `hashType` with the scriptPubKey as script code; the
input's witness is empty when WITNESS is set; and `sig` is not the key
hash. -/
theorem scriptCheck_payToPubKeyHash (flags : Flags) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8} {pubkey : List UInt8}
    (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      [0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac])
    (hscriptSig : input.scriptSig.code.val =
      pushEncoding (Der.encode r s ++ [hashType]) ++ pushEncoding pubkey)
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s))
    (hne : Der.encode r s ++ [hashType] ≠ Hash160.hash160 pubkey) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey,
    verifyScript_payToPubKeyHash flags ⟨coins.map Coin.output, i, tx⟩ hk0 hkn hpk hsign hne
      hwitness]
  rfl

/-- For a private key `d` and a nonce `k` in `[1, n-1]`, the P2PKH spend
with the compressed SEC1 encoding of `d·G` as public key passes
`scriptCheck` under every flag set, on the hypotheses of
`scriptCheck_payToPubKeyHash`. -/
theorem scriptCheck_payToPubKeyHash_compressed (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k) (hkn : k < groupOrder)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = [0x76, 0xa9, 0x14] ++
      Hash160.hash160 (serializeCompressed (Point.smul d Point.generator)) ++ [0x88, 0xac])
    (hscriptSig : input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]) ++
      pushEncoding (serializeCompressed (Point.smul d Point.generator)))
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy ([0x76, 0xa9, 0x14] ++
      Hash160.hash160 (serializeCompressed (Point.smul d Point.generator)) ++ [0x88, 0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s))
    (hne : Der.encode r s ++ [hashType] ≠
      Hash160.hash160 (serializeCompressed (Point.smul d Point.generator))) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_payToPubKeyHash flags hk0 hkn (parseSec1_serializeCompressed_smul hd0 hdn) hlen
    hinput hcoin hscriptPubKey hscriptSig hwitness hsign hne

/-- For a private key `d` and a nonce `k` in `[1, n-1]`, the P2PKH spend
with the uncompressed SEC1 encoding of `d·G` as public key passes
`scriptCheck` under every flag set, on the hypotheses of
`scriptCheck_payToPubKeyHash`. -/
theorem scriptCheck_payToPubKeyHash_uncompressed (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    (hd0 : 0 < d) (hdn : d < groupOrder) (hk0 : 0 < k) (hkn : k < groupOrder)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = [0x76, 0xa9, 0x14] ++
      Hash160.hash160 (serializeUncompressed (Point.smul d Point.generator)) ++ [0x88, 0xac])
    (hscriptSig : input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]) ++
      pushEncoding (serializeUncompressed (Point.smul d Point.generator)))
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.legacy ([0x76, 0xa9, 0x14] ++
      Hash160.hash160 (serializeUncompressed (Point.smul d Point.generator)) ++ [0x88, 0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s))
    (hne : Der.encode r s ++ [hashType] ≠
      Hash160.hash160 (serializeUncompressed (Point.smul d Point.generator))) :
    scriptCheck flags coins i tx = true :=
  scriptCheck_payToPubKeyHash flags hk0 hkn (parseSec1_serializeUncompressed_smul hd0 hdn) hlen
    hinput hcoin hscriptPubKey hscriptSig hwitness hsign hne

end BtcLean.Script
