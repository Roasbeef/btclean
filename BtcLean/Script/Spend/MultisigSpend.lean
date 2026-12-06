import BtcLean.Script.Spend.MultisigScript
import BtcLean.Script.Spend.ScriptCheck

/-!
  # Completeness of the m-of-n multisig spend: bare, P2SH, P2WSH, P2SH-P2WSH

  The multisig script `OP_m <key_1> … <key_n> OP_n OP_CHECKMULTISIG`, for
  `1 ≤ m ≤ n ≤ 16` keys of at most 75 bytes, is spent by `m` signatures
  above an empty dummy element, `sig_1` first. This module shows that the
  spend passes `scriptCheck` whenever the signatures were made with
  `Ecdsa.sign` over the signature hash Core computes, each under the secret
  key of a different key, in key order. The statement is general in `m`,
  `n` and the choice of signing keys: the signing keys are any sublist
  `chosen` of the keys, and `List.Forall₂ (EcdsaSigned digest) sigs chosen`
  says that signature `j` is an `Ecdsa.sign` signature by the secret key of
  `chosen[j]` over `digest` of its hash type.

  The four forms:

  * Bare: the multisig script is the scriptPubKey; the scriptSig pushes the
    dummy and the signatures. The signature hash is the legacy one with the
    script as script code.
  * P2SH: the scriptPubKey is `OP_HASH160 <HASH160(redeem)> OP_EQUAL` for the
    multisig script `redeem`, and the scriptSig also pushes `redeem` last.
    The script code is `redeem`, with the legacy signature hash.
  * P2WSH: the scriptPubKey is `OP_0 <SHA256(witnessScript)>` for the
    multisig script, the scriptSig is empty, and the witness is the dummy,
    the signatures and the script. The signature hash is BIP143's, with the
    script as script code and the coin's value as amount.
  * P2SH-P2WSH: the P2WSH program `OP_0 <SHA256(witnessScript)>` is a P2SH
    redeem script. The scriptPubKey is `OP_HASH160 <HASH160(redeem)>
    OP_EQUAL`, the scriptSig is the single push of `redeem`, and the witness
    and signature hash are those of P2WSH.

  What each consensus flag needs:

  * DERSIG: every signature is strict DER (`Der.encode`).
  * NULLDUMMY: the dummy is the empty push `OP_0`, which NULLDUMMY accepts.
  * WITNESS: the bare and P2SH forms carry no witness program, so the
    input's witness must be empty. P2WSH needs WITNESS only to run the
    script; with WITNESS off the program is anyone-can-spend after its truth
    check.
  * P2SH: the P2SH form passes with and without it: without it only the
    script hash is checked. The P2SH-P2WSH form needs WITNESS to imply
    P2SH, as every mainnet block's flags satisfy: with WITNESS on and P2SH off
    its witness is unexpected (`WITNESS_UNEXPECTED`).
  * Legacy `FindAndDelete` (bare and P2SH): `OP_CHECKMULTISIG` removes the
    push of each signature from the script code before hashing. The
    theorems assume no signature is one of the keys, which makes the removal
    a no-op. A signature can never equal a key that parses
    (`encode_append_ne_of_parseSec1`), so the hypothesis only constrains
    keys that do not parse as SEC1 keys.

  Two hypotheses concern data the spender does not choose freely:

  * The P2WSH program `SHA256(witnessScript)` must be true as a stack
    element, since Core checks the top of the stack after the scriptPubKey
    (after the redeem script, for P2SH-P2WSH) before it runs the program.
    A script whose hash is all zeros, or zeros ending in `0x80`, would be
    unspendable.
  * The P2SH redeem script is pushed, so it must fit the 520-byte element
    limit: at most 15 compressed keys. That limit is consensus, so the
    theorem assumes it.

  Checked claims:
  * `EcdsaSigned.checkEcdsa`: the transaction checker accepts a signature
    from `Ecdsa.sign` over the signature hash it computes.
  * `verifyScript_multisig`, `scriptCheck_multisig`: the bare m-of-n spend.
  * `verifyScript_payToScriptHashMultisig`,
    `scriptCheck_payToScriptHashMultisig`: the P2SH m-of-n spend.
  * `verifyScript_payToWitnessScriptHashMultisig`,
    `scriptCheck_payToWitnessScriptHashMultisig`: the P2WSH m-of-n spend.
  * `verifyWitnessProgram_scriptHashMultisig`: the 32-byte version 0
    program of a multisig witness script verifies with the honest witness,
    wrapped in P2SH or not.
  * `verifyScript_payToScriptHashWitnessScriptHashMultisig`,
    `scriptCheck_payToScriptHashWitnessScriptHashMultisig`: the P2SH-P2WSH
    m-of-n spend, under every flag set in which WITNESS implies P2SH.
-/

namespace BtcLean.Script

open Interpreter BtcLean.Secp256k1

/-! ## Signatures -/

/-- `sig` is an ECDSA signature by the secret key of `key` over `digest` of
its hash type: for some `d`, a nonce `k` in `[1, n-1]` and a hash type,
`key` parses to `d·G`, `Ecdsa.sign d k` of the digest for that hash type is
`(r, s)`, and `sig` is `Der.encode r s` followed by the hash type. -/
def EcdsaSigned (digest : UInt8 → Hash256) (sig key : List UInt8) : Prop :=
  ∃ d k r s : Nat, ∃ hashType : UInt8, 0 < k ∧ k < groupOrder ∧
    parseSec1 key = some (Point.smul d Point.generator) ∧
    Ecdsa.sign d k (natOfBytes (digest hashType).bytes) = some (r, s) ∧
    sig = Der.encode r s ++ [hashType]

/-- A signature from `EcdsaSigned` is at most 73 bytes long. -/
theorem EcdsaSigned.length_le {digest : UInt8 → Hash256} {sig key : List UInt8}
    (h : EcdsaSigned digest sig key) : sig.length ≤ 73 := by
  obtain ⟨d, k, r, s, hashType, -, -, -, hsign, rfl⟩ := h
  obtain ⟨-, hrn, -, hsn⟩ := Ecdsa.sign_lt hsign
  exact encode_append_length_le hrn hsn hashType

/-- A signature from `EcdsaSigned` passes the consensus encoding rule under
every flag set. -/
theorem EcdsaSigned.checkSignatureEncoding {digest : UInt8 → Hash256} {sig key : List UInt8}
    (h : EcdsaSigned digest sig key) (flags : Flags) :
    Interpreter.checkSignatureEncoding flags sig = .ok () := by
  obtain ⟨d, k, r, s, hashType, -, -, -, hsign, rfl⟩ := h
  obtain ⟨-, hrn, -, hsn⟩ := Ecdsa.sign_lt hsign
  exact checkSignatureEncoding_encode flags hrn hsn hashType

/-- When the checker's ECDSA signature hash for a script code and signature
version is `digest` of the hash type, the checker accepts a signature that
is `EcdsaSigned digest` for the key. -/
theorem EcdsaSigned.checkEcdsa (ctx : SpendContext) {digest : UInt8 → Hash256}
    {sig key scriptCode : List UInt8} {sigVersion : SigVersion}
    (hdigest : ∀ hashType : UInt8,
      ctx.ecdsaSighash scriptCode sigVersion hashType.toUInt32 = some (digest hashType))
    (h : EcdsaSigned digest sig key) : ctx.checkEcdsa sig key scriptCode sigVersion = true := by
  obtain ⟨d, k, r, s, hashType, hk0, hkn, hpk, hsign, rfl⟩ := h
  exact ctx.checkEcdsa_encode_sign hk0 hkn hpk (hdigest hashType) hsign

/-- Every element on the left of a `List.Forall₂` relation is related to
some element on the right. -/
theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The canonical pushes of the empty dummy and signatures from
`EcdsaSigned`, run on the empty stack, leave the signatures above the dummy,
the last signature on top. -/
theorem eval_dummySignatures {flags : Flags} {sigVersion : SigVersion}
    {checker : SignatureChecker} {digest : UInt8 → Hash256}
    {sigs keys : List (List UInt8)} (hrel : List.Forall₂ (EcdsaSigned digest) sigs keys)
    (hm : sigs.length ≤ 16) :
    eval flags sigVersion checker 0 (([] :: sigs).flatMap pushEncoding) [] =
      .ok (sigs.reverse ++ [[]]) := by
  have := eval_pushes (flags := flags) (sigVersion := sigVersion) (checker := checker)
    (validationWeight := 0) ([] :: sigs) []
    (fun item h => by
      rcases List.mem_cons.mp h with rfl | h
      · simp
      · obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
        have := hk.length_le; omega)
    (by simp; omega) (by simp; omega)
  simpa using this

/-! ## Bare multisig -/

/-- Take keys `keys`, `n = keys.length ≤ 16`, each of at most 75 bytes, and
signatures `sigs`, `1 ≤ m = sigs.length`, none of which is a key. If the
signatures are `EcdsaSigned` by the keys of a sublist `chosen` of `keys`,
in order, over the legacy signature hash of the input with the multisig
script as script code, then under every flag set the scriptSig `OP_0 <sig_1>
… <sig_m>` spends the bare multisig scriptPubKey, provided the witness is
empty when WITNESS is set. -/
theorem verifyScript_multisig (flags : Flags) (ctx : SpendContext)
    {keys sigs chosen : List (List UInt8)} {witness : List (List UInt8)}
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) ctx.tx ctx.index hashType.toUInt32)
      sigs chosen)
    (hne : ∀ sig ∈ sigs, sig ∉ keys)
    (hwitness : flags.witness = true → witness = []) :
    verifyScript flags ctx (([] :: sigs).flatMap pushEncoding) (multisigScript sigs.length keys)
      witness = .ok () := by
  have hm : sigs.length ≤ keys.length := hrel.length_eq ▸ hsub.length_le
  have hne' : keys ≠ [] := by rintro rfl; simp only [List.length_nil] at hm; omega
  rw [verifyScript_eq_verifyLegacy flags ctx (witnessProgram?_multisigScript _ hkeys hne')
    (isPayToScriptHash_multisigScript hm0 (by omega) keys) hwitness,
    verifyLegacy_eq_ok_iff]
  refine ⟨_, [1], [], eval_dummySignatures hrel (by omega), ?_, rfl⟩
  refine eval_multisigScript (by decide) _ [] hm0 hn hkeys (by simp) (fun _ => rfl)
    (fun sig h => ?_) hsub ?_
  · obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
    exact hk.checkSignatureEncoding flags
  · rw [multisigScriptCode_multisigScript _ hm0 (by omega) hn hkeys sigs (fun sig h => by
      obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
      exact ⟨by have := hk.length_le; omega, hne sig h⟩)]
    exact hrel.imp fun sig key h =>
      h.checkEcdsa ctx (scriptCode := multisigScript sigs.length keys) (sigVersion := .base)
        (fun _ => rfl)

/-- Input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when the coin's scriptPubKey is
the multisig script for `1 ≤ m ≤ n ≤ 16` keys of at most 75 bytes, the
input's scriptSig is `OP_0 <sig_1> … <sig_m>`, its witness is empty when
WITNESS is set, no signature is a key, and the signatures are `EcdsaSigned`
by the keys of a sublist of the keys, in order, over the legacy signature
hash of the input with the multisig script as script code. -/
theorem scriptCheck_multisig (flags : Flags) {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {keys sigs chosen : List (List UInt8)}
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = multisigScript sigs.length keys)
    (hscriptSig : input.scriptSig.code.val = ([] :: sigs).flatMap pushEncoding)
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) tx i hashType.toUInt32) sigs chosen)
    (hne : ∀ sig ∈ sigs, sig ∉ keys) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey,
    verifyScript_multisig flags ⟨coins.map Coin.output, i, tx⟩ hm0 hn hkeys hsub hrel hne
      hwitness]
  rfl

/-! ## P2SH multisig -/

/-- Take a multisig redeem script `redeem` of at most 520 bytes for
`n ≤ 16` keys of at most 75 bytes, and `1 ≤ m` signatures, none of which is
a key, `EcdsaSigned` by the keys of a sublist of the keys, in order, over
the legacy signature hash of the input with `redeem` as script code. Under
every flag set the scriptSig `OP_0 <sig_1> … <sig_m> <redeem>` spends
`OP_HASH160 <HASH160(redeem)> OP_EQUAL`, provided the witness is empty when
WITNESS is set. -/
theorem verifyScript_payToScriptHashMultisig (flags : Flags) (ctx : SpendContext)
    {keys sigs chosen : List (List UInt8)} {witness : List (List UInt8)}
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (hredeem : (multisigScript sigs.length keys).length ≤ 520)
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) ctx.tx ctx.index hashType.toUInt32)
      sigs chosen)
    (hne : ∀ sig ∈ sigs, sig ∉ keys)
    (hwitness : flags.witness = true → witness = []) :
    verifyScript flags ctx
      (([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding)
      ([0xa9, 0x14] ++ Hash160.hash160 (multisigScript sigs.length keys) ++ [0x87])
      witness = .ok () := by
  have hm : sigs.length ≤ keys.length := hrel.length_eq ▸ hsub.length_le
  have hne' : keys ≠ [] := by rintro rfl; simp only [List.length_nil] at hm; omega
  have hh := Hash160.hash160_length (multisigScript sigs.length keys)
  have hsigLen : ∀ sig ∈ sigs, sig.length ≤ 73 := fun sig h => by
    obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
    exact hk.length_le
  have hitems : ∀ item ∈ [] :: sigs ++ [multisigScript sigs.length keys], item.length ≤ 520 := by
    intro item h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | h | rfl
    · simp
    · have := hsigLen item h; omega
    · exact hredeem
  have hsig : eval flags .base (ctx.signatureChecker none none) 0
      (([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding) [] =
      .ok (multisigScript sigs.length keys :: (sigs.reverse ++ [[]])) := by
    rw [eval_pushes _ [] hitems (by simp; omega) (by simp; omega)]
    simp
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none)
      (([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding)
      ([0xa9, 0x14] ++ Hash160.hash160 (multisigScript sigs.length keys) ++ [0x87]) =
      .ok (multisigScript sigs.length keys :: (sigs.reverse ++ [[]])) := by
    unfold verifyLegacyStacks
    rw [hsig]
    dsimp only
    rw [eval_scriptHashScript flags _ _ hh (by simp; omega)]
    have hone : castToBool [1] = true := by decide
    simp only [decide_true, encodeBool, ↓reduceIte, hone]
  have hredeemEval : eval flags .base (ctx.signatureChecker none none) 0
      (multisigScript sigs.length keys) (sigs.reverse ++ [[]]) = .ok [[1]] := by
    refine eval_multisigScript (by decide) _ [] hm0 hn hkeys (by simp) (fun _ => rfl)
      (fun sig h => ?_) hsub ?_
    · obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
      exact hk.checkSignatureEncoding flags
    · rw [multisigScriptCode_multisigScript _ hm0 (by omega) hn hkeys sigs (fun sig h =>
        ⟨by have := hsigLen sig h; omega, hne sig h⟩)]
      exact hrel.imp fun sig key h =>
      h.checkEcdsa ctx (scriptCode := multisigScript sigs.length keys) (sigVersion := .base)
        (fun _ => rfl)
  have hpay (hp : flags.p2sh = true) :
      verifyPayToScriptHash flags ctx
        (([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding) witness
        (multisigScript sigs.length keys :: (sigs.reverse ++ [[]])) = .ok false := by
    have hone : castToBool [1] = true := by decide
    unfold verifyPayToScriptHash
    simp only [isPushOnly_pushes _ hitems, Bool.not_true, Bool.false_eq_true, ite_false,
      hredeemEval, hone, Bool.not_true, witnessProgram?_multisigScript _ hkeys hne']
    cases flags.witness <;> rfl
  exact verifyScript_eq_ok_of_payToScriptHash hlegacy (witnessProgram?_scriptHashScript _)
    (isPayToScriptHash_scriptHashScript hh) hpay (fun hw => Or.inr (hwitness hw))

/-- Input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when, for a multisig redeem script
`redeem` of at most 520 bytes for `1 ≤ m ≤ n ≤ 16` keys of at most 75 bytes:
the coin's scriptPubKey is `OP_HASH160 <HASH160(redeem)> OP_EQUAL`; the
input's scriptSig is `OP_0 <sig_1> … <sig_m> <redeem>`; its witness is empty
when WITNESS is set; no signature is a key; and the signatures are
`EcdsaSigned` by the keys of a sublist of the keys, in order, over the
legacy signature hash of the input with `redeem` as script code. -/
theorem scriptCheck_payToScriptHashMultisig (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {keys sigs chosen : List (List UInt8)}
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (hredeem : (multisigScript sigs.length keys).length ≤ 520)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++ Hash160.hash160 (multisigScript sigs.length keys) ++ [0x87])
    (hscriptSig : input.scriptSig.code.val =
      ([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding)
    (hwitness : flags.witness = true → tx.inputWitness i = [])
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) tx i hashType.toUInt32) sigs chosen)
    (hne : ∀ sig ∈ sigs, sig ∉ keys) :
    scriptCheck flags coins i tx = true := by
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey,
    verifyScript_payToScriptHashMultisig flags ⟨coins.map Coin.output, i, tx⟩ hm0 hn hkeys
      hredeem hsub hrel hne hwitness]
  rfl

/-! ## P2WSH multisig -/

/-- Take a multisig witness script for `n ≤ 16` keys of at most 75 bytes
whose SHA-256 is true as a stack element, and `1 ≤ m` signatures
`EcdsaSigned` by the keys of a sublist of the keys, in order, over the
BIP143 signature hash of the input with the witness script as script code
and the input's spent amount. Under every flag set, the empty scriptSig and
the witness `<> <sig_1> … <sig_m> <witnessScript>` spend
`OP_0 <SHA256(witnessScript)>`. -/
theorem verifyScript_payToWitnessScriptHashMultisig (flags : Flags) (ctx : SpendContext)
    {keys sigs chosen : List (List UInt8)}
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (htrue : castToBool (Sha256.sha256 (multisigScript sigs.length keys)) = true)
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) ctx.amount ctx.tx ctx.index
        hashType.toUInt32) sigs chosen) :
    verifyScript flags ctx []
      ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))
      ([] :: sigs ++ [multisigScript sigs.length keys]) = .ok () := by
  have hm : sigs.length ≤ keys.length := hrel.length_eq ▸ hsub.length_le
  have hh := Sha256.sha256_length (multisigScript sigs.length keys)
  have hsigLen : ∀ sig ∈ sigs, sig.length ≤ 73 := fun sig h => by
    obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
    exact hk.length_le
  have hspk : [0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys) =
      [[], Sha256.sha256 (multisigScript sigs.length keys)].flatMap pushEncoding := by
    simp [hh, pushEncoding]
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none) []
      ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) = .ok [] := by
    unfold verifyLegacyStacks
    rw [eval_nil]
    dsimp only
    rw [hspk, eval_pushes _ []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> simp [hh])
      (by simp) (by simp)]
    simp [htrue]
  have hprogram : witnessProgram? ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))
      = some (0, Sha256.sha256 (multisigScript sigs.length keys)) := by
    simp [witnessProgram?, hh]
  have hp2sh : isPayToScriptHash
      ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) = false := by
    simp [isPayToScriptHash]
  have hscript : eval flags .witnessV0 (ctx.signatureChecker none none) 0
      (multisigScript sigs.length keys) (sigs.reverse ++ [[]]) = .ok [[1]] := by
    refine eval_multisigScript (by decide) _ [] hm0 hn hkeys (by simp) (fun _ => rfl)
      (fun sig h => ?_) hsub ?_
    · obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
      exact hk.checkSignatureEncoding flags
    · exact hrel.imp fun sig key h =>
        h.checkEcdsa ctx (scriptCode := multisigScript sigs.length keys)
          (sigVersion := .witnessV0) (fun _ => rfl)
  have hsmall : ¬ ((sigs.reverse ++ [[]]).any fun element =>
      decide (520 < element.length)) = true := by
    simp only [List.any_append, List.any_reverse, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists, not_and]
    exact ⟨fun sig h => by have := hsigLen sig h; omega, by simp⟩
  have hone : castToBool [1] = true := by decide
  have hwp : verifyWitnessProgram flags ctx ([] :: sigs ++ [multisigScript sigs.length keys]) 0
      (Sha256.sha256 (multisigScript sigs.length keys)) false = .ok () := by
    simp only [verifyWitnessProgram, ↓reduceIte, hh, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, List.dropLast_concat, executeWitnessScript, reduceCtorEq, false_and,
      List.reverse_cons, hsmall, hscript, hone]
  unfold verifyScript
  rw [hlegacy]
  simp only [List.cons_append, List.nil_append] at hprogram hp2sh hwp
  cases hw : flags.witness
  · simp [bind, Except.bind, hp2sh]
  · simp [bind, Except.bind, hprogram, hp2sh, hwp, Except.map]

/-- Input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set when, for a multisig witness
script for `1 ≤ m ≤ n ≤ 16` keys of at most 75 bytes whose SHA-256 is true
as a stack element: the coin's scriptPubKey is
`OP_0 <SHA256(witnessScript)>`; the input's scriptSig is empty; its witness
is `<> <sig_1> … <sig_m> <witnessScript>`; and the signatures are
`EcdsaSigned` by the keys of a sublist of the keys, in order, over the
BIP143 signature hash of the input with the witness script as script code
and the coin's value as amount. -/
theorem scriptCheck_payToWitnessScriptHashMultisig (flags : Flags) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {keys sigs chosen : List (List UInt8)}
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (htrue : castToBool (Sha256.sha256 (multisigScript sigs.length keys)) = true)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      [0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))
    (hscriptSig : input.scriptSig.code.val = [])
    (hwitness : tx.inputWitness i = [] :: sigs ++ [multisigScript sigs.length keys])
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) coin.output.value tx i
        hashType.toUInt32) sigs chosen) :
    scriptCheck flags coins i tx = true := by
  have hamount : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount = coin.output.value := by
    simp [SpendContext.amount, hcoin]
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitness,
    verifyScript_payToWitnessScriptHashMultisig flags ⟨coins.map Coin.output, i, tx⟩ hm0 hn
      hkeys htrue hsub (by rw [hamount]; exact hrel)]
  rfl

/-! ## P2SH-P2WSH multisig -/

/-- Take a multisig witness script for `n ≤ 16` keys of at most 75 bytes,
and `1 ≤ m` signatures `EcdsaSigned` by the keys of a sublist of the keys,
in order, over the BIP143 signature hash of the input with the witness
script as script code and the input's spent amount. Wrapped in P2SH or not,
the 32-byte version 0 program `SHA256(witnessScript)` verifies with the
witness `<> <sig_1> … <sig_m> <witnessScript>`. -/
theorem verifyWitnessProgram_scriptHashMultisig (flags : Flags) (ctx : SpendContext)
    {keys sigs chosen : List (List UInt8)} (isP2sh : Bool)
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) ctx.amount ctx.tx ctx.index
        hashType.toUInt32) sigs chosen) :
    verifyWitnessProgram flags ctx ([] :: sigs ++ [multisigScript sigs.length keys]) 0
      (Sha256.sha256 (multisigScript sigs.length keys)) isP2sh = .ok () := by
  have hh := Sha256.sha256_length (multisigScript sigs.length keys)
  have hsigLen : ∀ sig ∈ sigs, sig.length ≤ 73 := fun sig h => by
    obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
    exact hk.length_le
  have hscript : eval flags .witnessV0 (ctx.signatureChecker none none) 0
      (multisigScript sigs.length keys) (sigs.reverse ++ [[]]) = .ok [[1]] := by
    refine eval_multisigScript (by decide) _ [] hm0 hn hkeys (by simp) (fun _ => rfl)
      (fun sig h => ?_) hsub ?_
    · obtain ⟨key, -, hk⟩ := exists_of_forall₂ hrel h
      exact hk.checkSignatureEncoding flags
    · exact hrel.imp fun sig key h =>
        h.checkEcdsa ctx (scriptCode := multisigScript sigs.length keys)
          (sigVersion := .witnessV0) (fun _ => rfl)
  have hsmall : ¬ ((sigs.reverse ++ [[]]).any fun element =>
      decide (520 < element.length)) = true := by
    simp only [List.any_append, List.any_reverse, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, not_or, not_exists, not_and]
    exact ⟨fun sig h => by have := hsigLen sig h; omega, by simp⟩
  have hone : castToBool [1] = true := by decide
  simp only [verifyWitnessProgram, ↓reduceIte, hh, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, List.dropLast_concat, executeWitnessScript, reduceCtorEq, false_and,
    List.reverse_cons, hsmall, hscript, hone]

/-- Take a multisig witness script for `n ≤ 16` keys of at most 75 bytes
whose SHA-256 is true as a stack element, the redeem script
`redeem = OP_0 <SHA256(witnessScript)>`, and `1 ≤ m` signatures
`EcdsaSigned` by the keys of a sublist of the keys, in order, over the
BIP143 signature hash of the input with the witness script as script code
and the input's spent amount. Under every flag set in which WITNESS implies
P2SH, the scriptSig that pushes `redeem` and the witness
`<> <sig_1> … <sig_m> <witnessScript>` spend
`OP_HASH160 <HASH160(redeem)> OP_EQUAL`. -/
theorem verifyScript_payToScriptHashWitnessScriptHashMultisig (flags : Flags)
    (ctx : SpendContext) {keys sigs chosen : List (List UInt8)}
    (hflags : flags.witness = true → flags.p2sh = true)
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (htrue : castToBool (Sha256.sha256 (multisigScript sigs.length keys)) = true)
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) ctx.amount ctx.tx ctx.index
        hashType.toUInt32) sigs chosen) :
    verifyScript flags ctx
      (pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)))
      ([0xa9, 0x14] ++
        Hash160.hash160 ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) ++
        [0x87])
      ([] :: sigs ++ [multisigScript sigs.length keys]) = .ok () := by
  have hh := Sha256.sha256_length (multisigScript sigs.length keys)
  have hh' := Hash160.hash160_length
    ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))
  have hredeemLen :
      ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)).length = 34 := by
    simp [hh]
  have hsig : eval flags .base (ctx.signatureChecker none none) 0
      (pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))) [] =
      .ok [[0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)] := by
    have := eval_pushes (flags := flags) (sigVersion := .base)
      (checker := ctx.signatureChecker none none) (validationWeight := 0)
      [[0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)] []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; omega)
      (by simp) (by simp)
    simpa using this
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none)
      (pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)))
      ([0xa9, 0x14] ++
        Hash160.hash160 ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) ++
        [0x87]) =
      .ok [[0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)] := by
    unfold verifyLegacyStacks
    rw [hsig]
    dsimp only
    rw [eval_scriptHashScript flags _ [] hh' (by simp)]
    have hone : castToBool [1] = true := by decide
    simp only [decide_true, encodeBool, ↓reduceIte, hone]
  have hredeem : eval flags .base (ctx.signatureChecker none none) 0
      ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) [] =
      .ok [Sha256.sha256 (multisigScript sigs.length keys), []] := by
    have hspk : [0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys) =
        [[], Sha256.sha256 (multisigScript sigs.length keys)].flatMap pushEncoding := by
      simp [hh, pushEncoding]
    rw [hspk, eval_pushes _ []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> simp [hh])
      (by simp) (by simp)]
    rfl
  have hprogram : witnessProgram? ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))
      = some (0, Sha256.sha256 (multisigScript sigs.length keys)) := by
    simp [witnessProgram?, hh]
  have hpush : isPushOnly
      (pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys))) = true := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using isPushOnly_pushes
      [[0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; omega)
  have hwp := verifyWitnessProgram_scriptHashMultisig flags ctx true hm0 hn hkeys hsub hrel
  simp only [List.cons_append] at hwp
  have hp2sh (hp : flags.p2sh = true) :
      verifyPayToScriptHash flags ctx
        (pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)))
        ([] :: sigs ++ [multisigScript sigs.length keys])
        [[0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)] =
        .ok flags.witness := by
    unfold verifyPayToScriptHash
    simp only [hpush, Bool.not_true, Bool.false_eq_true, ite_false, hredeem, htrue, hprogram]
    cases flags.witness
    · rfl
    · simp [hwp, Except.map]
  exact verifyScript_eq_ok_of_payToScriptHash hlegacy (witnessProgram?_scriptHashScript _)
    (isPayToScriptHash_scriptHashScript hh') hp2sh (fun hw => Or.inl ⟨hflags hw, hw⟩)

/-- Input `i` of `tx`, spending coin `i` of `coins` (one coin per input),
passes `scriptCheck` under every flag set in which WITNESS implies P2SH
when, for a multisig witness script for `1 ≤ m ≤ n ≤ 16` keys of at most
75 bytes whose SHA-256 is true as a stack element and the redeem script
`redeem = OP_0 <SHA256(witnessScript)>`: the coin's scriptPubKey is
`OP_HASH160 <HASH160(redeem)> OP_EQUAL`; the input's scriptSig is the push
of `redeem`; its witness is `<> <sig_1> … <sig_m> <witnessScript>`; and the
signatures are `EcdsaSigned` by the keys of a sublist of the keys, in
order, over the BIP143 signature hash of the input with the witness script
as script code and the coin's value as amount. -/
theorem scriptCheck_payToScriptHashWitnessScriptHashMultisig (flags : Flags)
    {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
    {keys sigs chosen : List (List UInt8)}
    (hflags : flags.witness = true → flags.p2sh = true)
    (hm0 : 1 ≤ sigs.length) (hn : keys.length ≤ 16) (hkeys : ∀ key ∈ keys, key.length ≤ 75)
    (htrue : castToBool (Sha256.sha256 (multisigScript sigs.length keys)) = true)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++
        Hash160.hash160 ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) ++
        [0x87])
    (hscriptSig : input.scriptSig.code.val =
      pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)))
    (hwitness : tx.inputWitness i = [] :: sigs ++ [multisigScript sigs.length keys])
    (hsub : chosen.Sublist keys)
    (hrel : List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) coin.output.value tx i
        hashType.toUInt32) sigs chosen) :
    scriptCheck flags coins i tx = true := by
  have hamount : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount = coin.output.value := by
    simp [SpendContext.amount, hcoin]
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitness,
    verifyScript_payToScriptHashWitnessScriptHashMultisig flags ⟨coins.map Coin.output, i, tx⟩
      hflags hm0 hn hkeys htrue hsub (by rw [hamount]; exact hrel)]
  rfl

end BtcLean.Script
