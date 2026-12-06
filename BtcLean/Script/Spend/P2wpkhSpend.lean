import BtcLean.Script.Spend.EcdsaScripts
import BtcLean.Script.Spend.ScriptCheck

/-!
  # Completeness of the P2WPKH spend, native and P2SH-wrapped

  A version 0 witness program of 20 bytes, `OP_0 <h>` with `h` the HASH160
  of a SEC1 public key for `d·G`, is spent by the witness `<sig || hashType>
  <pubkey>`: BIP141 runs the key-hash script `OP_DUP OP_HASH160 <h>
  OP_EQUALVERIFY OP_CHECKSIG` on it under the witness v0 signature version.
  The P2SH-wrapped form puts `OP_0 <h>` in a redeem script, so the
  scriptPubKey is `OP_HASH160 <HASH160(OP_0 <h>)> OP_EQUAL` and the
  scriptSig is the single push of the redeem script. This module shows that
  a signature made with `Ecdsa.sign d k` over the BIP143 signature hash of
  the input, with the key-hash script as script code and the coin's value as
  amount, passes `scriptCheck` in both forms.

  What each consensus flag needs:

  * DERSIG: `Der.encode r s` is strict DER, as for P2PKH.
  * WITNESS off: the native output is anyone-can-spend after its truth check;
    the wrapped output runs only its redeem script, which leaves the true
    program on the stack. Both spends pass.
  * WITNESS on: the program runs the key-hash script. Witness v0 has no
    `FindAndDelete`, so no hypothesis about the signature bytes is needed.
    WITNESS_PUBKEYTYPE (compressed keys only) is policy, so an uncompressed
    key passes too.
  * P2SH, wrapped form only: Core asserts that WITNESS implies P2SH; with
    WITNESS on and P2SH off a wrapped spend's witness is unexpected
    (`WITNESS_UNEXPECTED`). The wrapped theorem assumes WITNESS implies P2SH,
    as every block's flags satisfy.

  One hypothesis is about the key hash: Core requires the top of the stack
  after the scriptPubKey (and, wrapped, after the redeem script) to be true,
  and that top is `h`. The theorems assume `h` is true as a stack element;
  a key whose HASH160 is all zeros, or zeros ending in `0x80`, would make
  the output unspendable.

  Checked claims:
  * `verifyWitnessProgram_keyHash`: the 20-byte version 0 program `h` of
    `pubkey`, with the witness `<sig || hashType> <pubkey>`, verifies when
    `(r, s)` is `Ecdsa.sign d k` of the BIP143 signature hash with the
    key-hash script as script code, wrapped or not.
  * `verifyScript_payToWitnessPubKeyHash`,
    `scriptCheck_payToWitnessPubKeyHash`: the native spend passes under
    every flag set.
  * `verifyScript_payToScriptHashWitnessPubKeyHash`,
    `scriptCheck_payToScriptHashWitnessPubKeyHash`: the P2SH-wrapped spend
    passes under every flag set in which WITNESS implies P2SH.
-/

namespace BtcLean.Script

open Interpreter BtcLean.Secp256k1

/-- Under the legacy signature version, the version 0 program script
`OP_0 <h>` of a 20-byte `h`, run on the empty stack, leaves `h` above the
empty element. -/
theorem eval_keyHashProgram (flags : Flags) (checker : SignatureChecker) {h : List UInt8}
    (hh : h.length = 20) :
    eval flags .base checker 0 ([0x00, 0x14] ++ h) [] = .ok [h, []] := by
  have hspk : [0x00, 0x14] ++ h = [[], h].flatMap pushEncoding := by
    simp [hh, pushEncoding]
  rw [hspk, eval_pushes [[], h] []
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> simp [hh])
    (by simp) (by simp)]
  rfl

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G`, the version 0 witness program `HASH160(pubkey)`, with the witness
`<Der.encode r s ++ [hashType]> <pubkey>`, verifies, wrapped in P2SH or not,
when `(r, s)` is `Ecdsa.sign d k` of the BIP143 signature hash of the input
for `hashType`, with the key-hash script as script code and the input's
spent amount. -/
theorem verifyWitnessProgram_keyHash (flags : Flags) (ctx : SpendContext) {d k r s : Nat}
    {hashType : UInt8} {pubkey : List UInt8} (isP2sh : Bool) (hk0 : 0 < k)
    (hkn : k < groupOrder) (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      (payToWitnessKeyHashScript (Hash160.hash160 pubkey)) ctx.amount ctx.tx ctx.index
      hashType.toUInt32).bytes) = some (r, s)) :
    verifyWitnessProgram flags ctx [Der.encode r s ++ [hashType], pubkey] 0
      (Hash160.hash160 pubkey) isP2sh = .ok () := by
  obtain ⟨-, hrn, -, hsn⟩ := Ecdsa.sign_lt hsign
  have hh := Hash160.hash160_length pubkey
  have hsigLen := encode_append_length_le hrn hsn hashType
  have hpkLen : pubkey.length ≤ 75 := by rcases parseSec1_length hpk with h | h <;> omega
  have hcheck : (ctx.signatureChecker none none).checkEcdsa (Der.encode r s ++ [hashType]) pubkey
      (ecdsaScriptCode .witnessV0 (payToWitnessKeyHashScript (Hash160.hash160 pubkey))
        (Der.encode r s ++ [hashType])) .witnessV0 = true :=
    ctx.checkEcdsa_encode_sign (sigVersion := .witnessV0) hk0 hkn hpk rfl hsign
  have heval := eval_keyHashScript (flags := flags) (sigVersion := .witnessV0) (by decide)
    (ctx.signatureChecker none none) [] hh rfl (by simp)
    (checkSignatureEncoding_encode flags hrn hsn hashType)
  rw [hcheck] at heval
  have hsmall : ¬ ([pubkey, Der.encode r s ++ [hashType]].any fun element =>
      decide (520 < element.length)) = true := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
    omega
  simp only [verifyWitnessProgram, ↓reduceIte, hh, List.length_cons,
    List.length_nil, executeWitnessScript, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, reduceCtorEq, false_and, hsmall, heval]
  rfl

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G` whose HASH160 is true as a stack element, the native P2WPKH
scriptPubKey `OP_0 <HASH160(pubkey)>`, with an empty scriptSig and the
witness `<sig> <pubkey>` for `sig = Der.encode r s ++ [hashType]`, verifies
under every flag set when `(r, s)` is `Ecdsa.sign d k` of the BIP143
signature hash of the input for `hashType`, with the key-hash script as
script code and the input's spent amount. -/
theorem verifyScript_payToWitnessPubKeyHash (flags : Flags) (ctx : SpendContext)
    {d k r s : Nat} {hashType : UInt8} {pubkey : List UInt8} (hk0 : 0 < k)
    (hkn : k < groupOrder) (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (htrue : castToBool (Hash160.hash160 pubkey) = true)
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) ctx.amount ctx.tx ctx.index
      hashType.toUInt32).bytes) = some (r, s)) :
    verifyScript flags ctx [] ([0x00, 0x14] ++ Hash160.hash160 pubkey)
      [Der.encode r s ++ [hashType], pubkey] = .ok () := by
  have hh := Hash160.hash160_length pubkey
  have hcode : [0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac] =
      payToWitnessKeyHashScript (Hash160.hash160 pubkey) := by
    simp [payToWitnessKeyHashScript,
      pushEncoding_of_length_le (show (Hash160.hash160 pubkey).length ≤ 75 by omega), hh]
  rw [hcode] at hsign
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none) []
      ([0x00, 0x14] ++ Hash160.hash160 pubkey) = .ok [] := by
    unfold verifyLegacyStacks
    rw [eval_nil]
    dsimp only
    rw [eval_keyHashProgram flags _ hh]
    simp [htrue]
  have hprogram : witnessProgram? ([0x00, 0x14] ++ Hash160.hash160 pubkey) =
      some (0, Hash160.hash160 pubkey) := by
    simp [witnessProgram?, hh]
  have hp2sh : isPayToScriptHash ([0x00, 0x14] ++ Hash160.hash160 pubkey) = false := by
    simp [isPayToScriptHash]
  unfold verifyScript
  rw [hlegacy]
  simp only [List.cons_append, List.nil_append] at hprogram hp2sh
  cases hw : flags.witness
  · simp [bind, Except.bind, hp2sh]
  · simp [bind, Except.bind, hprogram, hp2sh,
      verifyWitnessProgram_keyHash flags ctx false hk0 hkn hpk hsign, Except.map]

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G` whose HASH160 is true as a stack element, input `i` of `tx`, spending
coin `i` of `coins` (one coin per input), passes `scriptCheck` under every
flag set when: the coin's scriptPubKey is `OP_0 <HASH160(pubkey)>`; the
input's scriptSig is empty; its witness is `<sig> <pubkey>` for
`sig = Der.encode r s ++ [hashType]`; and `(r, s)` is `Ecdsa.sign d k` of the
BIP143 signature hash of the input for `hashType`, with the key-hash script
`OP_DUP OP_HASH160 <HASH160(pubkey)> OP_EQUALVERIFY OP_CHECKSIG` as script
code and the coin's value as amount. -/
theorem scriptCheck_payToWitnessPubKeyHash (flags : Flags) {coins : List Coin} {tx : Tx}
    {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    {pubkey : List UInt8} (hk0 : 0 < k) (hkn : k < groupOrder)
    (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (htrue : castToBool (Hash160.hash160 pubkey) = true)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val = [0x00, 0x14] ++ Hash160.hash160 pubkey)
    (hscriptSig : input.scriptSig.code.val = [])
    (hwitness : tx.inputWitness i = [Der.encode r s ++ [hashType], pubkey])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) coin.output.value tx i
      hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck flags coins i tx = true := by
  have hamount : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount = coin.output.value := by
    simp [SpendContext.amount, hcoin]
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitness,
    verifyScript_payToWitnessPubKeyHash flags ⟨coins.map Coin.output, i, tx⟩ hk0 hkn hpk htrue
      (by rw [hamount]; exact hsign)]
  rfl

/-- The P2SH-wrapped P2WPKH redeem script `OP_0 <HASH160(pubkey)>`. -/
def payToScriptHashWitnessRedeemScript (pubkey : List UInt8) : List UInt8 :=
  [0x00, 0x14] ++ Hash160.hash160 pubkey

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G` whose HASH160 is true as a stack element, take the redeem script
`redeem = OP_0 <HASH160(pubkey)>`. Under every flag set in which WITNESS
implies P2SH, the scriptPubKey `OP_HASH160 <HASH160(redeem)> OP_EQUAL`,
spent with the scriptSig that pushes `redeem` and the witness `<sig>
<pubkey>` for `sig = Der.encode r s ++ [hashType]`, verifies when `(r, s)`
is `Ecdsa.sign d k` of the BIP143 signature hash of the input for
`hashType`, with the key-hash script as script code and the input's spent
amount. -/
theorem verifyScript_payToScriptHashWitnessPubKeyHash (flags : Flags) (ctx : SpendContext)
    {d k r s : Nat} {hashType : UInt8} {pubkey : List UInt8}
    (hflags : flags.witness = true → flags.p2sh = true) (hk0 : 0 < k)
    (hkn : k < groupOrder) (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (htrue : castToBool (Hash160.hash160 pubkey) = true)
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) ctx.amount ctx.tx ctx.index
      hashType.toUInt32).bytes) = some (r, s)) :
    verifyScript flags ctx (pushEncoding (payToScriptHashWitnessRedeemScript pubkey))
      ([0xa9, 0x14] ++ Hash160.hash160 (payToScriptHashWitnessRedeemScript pubkey) ++ [0x87])
      [Der.encode r s ++ [hashType], pubkey] = .ok () := by
  have hh := Hash160.hash160_length pubkey
  have hh' := Hash160.hash160_length (payToScriptHashWitnessRedeemScript pubkey)
  have hredeemLen : (payToScriptHashWitnessRedeemScript pubkey).length = 22 := by
    simp [payToScriptHashWitnessRedeemScript, hh]
  have hcode : [0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac] =
      payToWitnessKeyHashScript (Hash160.hash160 pubkey) := by
    simp [payToWitnessKeyHashScript,
      pushEncoding_of_length_le (show (Hash160.hash160 pubkey).length ≤ 75 by omega), hh]
  rw [hcode] at hsign
  have hsig : eval flags .base (ctx.signatureChecker none none) 0
      (pushEncoding (payToScriptHashWitnessRedeemScript pubkey)) [] =
      .ok [payToScriptHashWitnessRedeemScript pubkey] := by
    have := eval_pushes (flags := flags) (sigVersion := .base)
      (checker := ctx.signatureChecker none none) (validationWeight := 0)
      [payToScriptHashWitnessRedeemScript pubkey] []
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; omega)
      (by simp) (by simp)
    simpa using this
  have hlegacy : verifyLegacyStacks flags (ctx.signatureChecker none none)
      (pushEncoding (payToScriptHashWitnessRedeemScript pubkey))
      ([0xa9, 0x14] ++ Hash160.hash160 (payToScriptHashWitnessRedeemScript pubkey) ++ [0x87]) =
      .ok [payToScriptHashWitnessRedeemScript pubkey] := by
    unfold verifyLegacyStacks
    rw [hsig]
    dsimp only
    rw [eval_scriptHashScript flags _ [] hh' (by simp)]
    have hone : castToBool [1] = true := by decide
    simp only [decide_true, encodeBool, ↓reduceIte, hone]
  have hredeem : eval flags .base (ctx.signatureChecker none none) 0
      (payToScriptHashWitnessRedeemScript pubkey) [] = .ok [Hash160.hash160 pubkey, []] :=
    eval_keyHashProgram flags _ hh
  have hprogram : witnessProgram? (payToScriptHashWitnessRedeemScript pubkey) =
      some (0, Hash160.hash160 pubkey) := by
    simp [witnessProgram?, payToScriptHashWitnessRedeemScript, hh]
  have hpush : isPushOnly (pushEncoding (payToScriptHashWitnessRedeemScript pubkey)) = true := by
    simpa using isPushOnly_pushes [payToScriptHashWitnessRedeemScript pubkey]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ rfl; omega)
  have hwp := verifyWitnessProgram_keyHash flags ctx true hk0 hkn hpk hsign
  have hp2sh (hp : flags.p2sh = true) :
      verifyPayToScriptHash flags ctx (pushEncoding (payToScriptHashWitnessRedeemScript pubkey))
        [Der.encode r s ++ [hashType], pubkey] [payToScriptHashWitnessRedeemScript pubkey] =
        .ok flags.witness := by
    unfold verifyPayToScriptHash
    simp only [hpush, Bool.not_true, Bool.false_eq_true, ite_false, hredeem, htrue, hprogram]
    cases flags.witness
    · rfl
    · simp [hwp, Except.map]
  exact verifyScript_eq_ok_of_payToScriptHash hlegacy (witnessProgram?_scriptHashScript _)
    (isPayToScriptHash_scriptHashScript hh') hp2sh (fun hw => Or.inl ⟨hflags hw, hw⟩)

/-- For a nonce `k` in `[1, n-1]` and a public key `pubkey` that parses to
`d·G` whose HASH160 is true as a stack element, input `i` of `tx`, spending
coin `i` of `coins` (one coin per input), passes `scriptCheck` under every
flag set in which WITNESS implies P2SH when: the coin's scriptPubKey is
`OP_HASH160 <HASH160(redeem)> OP_EQUAL` for the redeem script
`redeem = OP_0 <HASH160(pubkey)>`; the input's scriptSig is the push of
`redeem`; its witness is `<sig> <pubkey>` for
`sig = Der.encode r s ++ [hashType]`; and `(r, s)` is `Ecdsa.sign d k` of the
BIP143 signature hash of the input for `hashType`, with the key-hash script
as script code and the coin's value as amount. -/
theorem scriptCheck_payToScriptHashWitnessPubKeyHash (flags : Flags) {coins : List Coin}
    {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {d k r s : Nat} {hashType : UInt8}
    {pubkey : List UInt8} (hflags : flags.witness = true → flags.p2sh = true) (hk0 : 0 < k)
    (hkn : k < groupOrder) (hpk : parseSec1 pubkey = some (Point.smul d Point.generator))
    (htrue : castToBool (Hash160.hash160 pubkey) = true)
    (hlen : coins.length = tx.body.inputs.val.length)
    (hinput : tx.body.inputs.val[i]? = some input) (hcoin : coins[i]? = some coin)
    (hscriptPubKey : coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++ Hash160.hash160 (payToScriptHashWitnessRedeemScript pubkey) ++ [0x87])
    (hscriptSig : input.scriptSig.code.val =
      pushEncoding (payToScriptHashWitnessRedeemScript pubkey))
    (hwitness : tx.inputWitness i = [Der.encode r s ++ [hashType], pubkey])
    (hsign : Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) coin.output.value tx i
      hashType.toUInt32).bytes) = some (r, s)) :
    scriptCheck flags coins i tx = true := by
  have hamount : (⟨coins.map Coin.output, i, tx⟩ : SpendContext).amount = coin.output.value := by
    simp [SpendContext.amount, hcoin]
  rw [scriptCheck_eq flags hlen hinput hcoin, hscriptSig, hscriptPubKey, hwitness,
    verifyScript_payToScriptHashWitnessPubKeyHash flags ⟨coins.map Coin.output, i, tx⟩ hflags hk0
      hkn hpk htrue (by rw [hamount]; exact hsign)]
  rfl

end BtcLean.Script
