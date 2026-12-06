import BtcLean.Script.Spend.Block
import BtcLean.Script.Spend.KeyPathSpend
import BtcLean.Script.Spend.ScriptPathSpend
import BtcLean.Script.Spend.P2pkhSpend
import BtcLean.Script.Spend.P2wpkhSpend
import BtcLean.Script.Spend.P2pkSpend
import BtcLean.Script.Spend.MultisigSpend

/-!
  # Signed inputs and the block's script rule

  The sign-then-spend theorems (`KeyPathSpend.lean`, `ScriptPathSpend.lean`,
  `P2pkhSpend.lean`, `P2wpkhSpend.lean`, `P2pkSpend.lean`,
  `MultisigSpend.lean`) each conclude `scriptCheck flags coins i tx = true`
  for one input. `connectBlockScriptsRule_holds_of_forall_scriptCheck`
  (`Block.lean`) turns that per-input conclusion, for every input of every
  non-coinbase transaction under the flags the block rule selects, into
  the block's script conjunct. This module gives the per-input hypothesis a
  name.

  Each `Signed…` predicate below is the hypothesis list of one
  sign-then-spend theorem, existentially closed over that theorem's
  parameters (secret keys, nonces, hash types, scripts, signatures), for a
  fixed input and spent coin. `SignedInput flags coins i tx` says that the
  coin list has one coin per input, and that input `i` and its coin satisfy
  one of the eleven predicates. It is a plain disjunction: no new type.

  The flag conditions stay inside the disjuncts, as conditions on the flags
  `SignedInput` is applied to. The Taproot key path and the two tapscript
  forms need WITNESS and TAPROOT on; the P2SH-wrapped witness forms need
  WITNESS to imply P2SH. The others hold under every flag set, with the
  witness empty under WITNESS where the theorem asks for it. For a block
  outside the exception list every one of these flags is on
  (`ScriptFlagParams.heightFlags_p2sh`, `_witness`, `_taproot`).
  `ScriptFlagParams.blockScriptFlags_p2sh_of_witness` shows WITNESS implies
  P2SH for every block whenever each exception entry satisfies it, as
  mainnet's do (`ScriptFlagParams.mainnet_blockScriptFlags_p2sh_of_witness`).

  The disjunction covers only the spend shapes the repository has theorems
  for. An input spending any other script (a timelock, a hash lock, a
  tapscript other than single-key or k-of-n `OP_CHECKSIGADD`) is not
  `SignedInput`, and a block containing one is outside the corollary, not
  rejected by it.

  Checked claims:
  * `SignedInput.scriptCheck`: a signed input passes `scriptCheck` under the
    flags it is signed for.
  * `connectBlockScriptsRule_holds_of_forall_signedInput`: a block whose
    coin lists match its transactions and whose every input of every
    non-coinbase transaction is `SignedInput` under the block's selected
    flags passes the block's script rule.
-/

namespace BtcLean.Script

open Interpreter BtcLean.Secp256k1 BtcLean.Secp256k1.Point Consensus

/-! ## The per-type hypothesis bundles -/

/-- Input `input` (index `i` of `tx`) spending `coin` is a Taproot key-path
spend signed with the tweaked secret key: WITNESS and TAPROOT are on, and
the hypotheses of `scriptCheck_keyPath_tweakSecKey` hold for some internal
secret key, nonce, merkle root, output key, hash type and signature. -/
def SignedKeyPath (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx) (input : TxIn)
    (coin : Coin) : Prop :=
  flags.witness = true ∧ flags.taproot = true ∧
  ∃ (d' k : Nat) (merkleRoot : List UInt8) (odd : Bool) (q : List UInt8) (hashType : UInt8)
    (element sig : List UInt8) (sighash : Hash256),
    0 < d' ∧ d' < groupOrder ∧
    Taproot.tweakPubKey (serializeXOnly (smul d' generator)) merkleRoot = some (odd, q) ∧
    input.scriptSig.code.val = [] ∧
    coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q ∧
    tx.inputWitness i = [element] ∧
    SpendContext.schnorrHashType element = some (hashType, sig) ∧
    Sighash.taproot (coins.map Coin.output) tx i hashType none none = some sighash ∧
    Schnorr.signWithNonce (Taproot.tweakSecKey d' merkleRoot) k sighash.bytes = some sig

/-- Input `input` (index `i` of `tx`) spending `coin` is a Taproot
script-path spend of the single-key tapscript: WITNESS and TAPROOT are on,
and the hypotheses of `scriptCheck_singleKeyTapscript` hold for some
internal key, leaf key, nonce, script, merkle path, output key, hash type
and signature. -/
def SignedSingleKeyTapscript (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  flags.witness = true ∧ flags.taproot = true ∧
  ∃ (d' d k : Nat) (script : List UInt8) (path : List (List UInt8)) (odd : Bool)
    (q : List UInt8) (hashType : UInt8) (element sig : List UInt8) (sighash : Hash256),
    script = singleKeyTapscript (serializeXOnly (smul d generator)) ∧
    0 < d' ∧ d' < groupOrder ∧
    (∀ e ∈ path, e.length = 32) ∧
    path.length ≤ Taproot.ControlBlock.maxPathLength ∧
    Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q) ∧
    input.scriptSig.code.val = [] ∧
    coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q ∧
    tx.inputWitness i = [element, script,
      Taproot.ControlBlock.build tapscriptLeafVersion odd (serializeXOnly (smul d' generator))
        path] ∧
    SpendContext.schnorrHashType element = some (hashType, sig) ∧
    Sighash.taproot (coins.map Coin.output) tx i hashType none
      (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
              codeSeparatorPosition := 0xFFFFFFFF }) = some sighash ∧
    Schnorr.signWithNonce d k sighash.bytes = some sig

/-- Input `input` (index `i` of `tx`) spending `coin` is a Taproot
script-path spend of the k-of-n `OP_CHECKSIGADD` tapscript: WITNESS and
TAPROOT are on, and the hypotheses of `scriptCheck_thresholdTapscript` hold
for some internal key, key and signature pairs, threshold, merkle path and
output key. -/
def SignedThresholdTapscript (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  flags.witness = true ∧ flags.taproot = true ∧
  ∃ (d' : Nat) (script : List UInt8) (first : List UInt8 × List UInt8)
    (pairs : List (List UInt8 × List UInt8)) (k : Nat) (path : List (List UInt8)) (odd : Bool)
    (q : List UInt8),
    script = thresholdTapscript first.1 (pairs.map Prod.fst) k ∧
    1 ≤ k ∧ k ≤ 16 ∧ pairs.length < 999 ∧
    (∀ p ∈ first :: pairs, p.1.length = 32) ∧
    (∀ p ∈ first :: pairs, p.2 = [] ∨
      ∃ d nonce hashType body sighash, p.1 = serializeXOnly (smul d generator) ∧
        SpendContext.schnorrHashType p.2 = some (hashType, body) ∧
        Sighash.taproot (coins.map Coin.output) tx i hashType none
          (some { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
                  codeSeparatorPosition := 0xFFFFFFFF }) = some sighash ∧
        Schnorr.signWithNonce d nonce sighash.bytes = some body) ∧
    (first :: pairs).countP (fun p => !p.2.isEmpty) = k ∧
    0 < d' ∧ d' < groupOrder ∧
    (∀ e ∈ path, e.length = 32) ∧
    path.length ≤ Taproot.ControlBlock.maxPathLength ∧
    Taproot.tweakPubKey (serializeXOnly (smul d' generator))
      (Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path) =
        some (odd, q) ∧
    input.scriptSig.code.val = [] ∧
    coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: q ∧
    tx.inputWitness i = (first.2 :: pairs.map Prod.snd).reverse ++
      [script, Taproot.ControlBlock.build tapscriptLeafVersion odd
        (serializeXOnly (smul d' generator)) path]

/-- Input `input` (index `i` of `tx`) spending `coin` is a P2PKH spend: the
hypotheses of `scriptCheck_payToPubKeyHash` hold for some secret key,
nonce, signature, hash type and public key. -/
def SignedPayToPubKeyHash (flags : Flags) (_coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  ∃ (d k r s : Nat) (hashType : UInt8) (pubkey : List UInt8),
    0 < k ∧ k < groupOrder ∧
    parseSec1 pubkey = some (Point.smul d Point.generator) ∧
    coin.output.scriptPubKey.code.val =
      [0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac] ∧
    input.scriptSig.code.val =
      pushEncoding (Der.encode r s ++ [hashType]) ++ pushEncoding pubkey ∧
    (flags.witness = true → tx.inputWitness i = []) ∧
    Ecdsa.sign d k (natOfBytes (Sighash.legacy
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s) ∧
    Der.encode r s ++ [hashType] ≠ Hash160.hash160 pubkey

/-- Input `input` (index `i` of `tx`) spending `coin` is a native P2WPKH
spend: the hypotheses of `scriptCheck_payToWitnessPubKeyHash` hold for some
secret key, nonce, signature, hash type and public key. -/
def SignedPayToWitnessPubKeyHash (_flags : Flags) (_coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  ∃ (d k r s : Nat) (hashType : UInt8) (pubkey : List UInt8),
    0 < k ∧ k < groupOrder ∧
    parseSec1 pubkey = some (Point.smul d Point.generator) ∧
    castToBool (Hash160.hash160 pubkey) = true ∧
    coin.output.scriptPubKey.code.val = [0x00, 0x14] ++ Hash160.hash160 pubkey ∧
    input.scriptSig.code.val = [] ∧
    tx.inputWitness i = [Der.encode r s ++ [hashType], pubkey] ∧
    Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) coin.output.value tx i
      hashType.toUInt32).bytes) = some (r, s)

/-- Input `input` (index `i` of `tx`) spending `coin` is a P2SH-wrapped
P2WPKH spend: WITNESS implies P2SH, and the hypotheses of
`scriptCheck_payToScriptHashWitnessPubKeyHash` hold for some secret key,
nonce, signature, hash type and public key. -/
def SignedPayToScriptHashWitnessPubKeyHash (flags : Flags) (_coins : List Coin) (i : Nat)
    (tx : Tx) (input : TxIn) (coin : Coin) : Prop :=
  (flags.witness = true → flags.p2sh = true) ∧
  ∃ (d k r s : Nat) (hashType : UInt8) (pubkey : List UInt8),
    0 < k ∧ k < groupOrder ∧
    parseSec1 pubkey = some (Point.smul d Point.generator) ∧
    castToBool (Hash160.hash160 pubkey) = true ∧
    coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++ Hash160.hash160 (payToScriptHashWitnessRedeemScript pubkey) ++ [0x87] ∧
    input.scriptSig.code.val = pushEncoding (payToScriptHashWitnessRedeemScript pubkey) ∧
    tx.inputWitness i = [Der.encode r s ++ [hashType], pubkey] ∧
    Ecdsa.sign d k (natOfBytes (Sighash.witnessV0
      ([0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]) coin.output.value tx i
      hashType.toUInt32).bytes) = some (r, s)

/-- Input `input` (index `i` of `tx`) spending `coin` is a P2PK spend: the
hypotheses of `scriptCheck_payToPubKey` hold for some secret key, nonce,
signature, hash type and public key. -/
def SignedPayToPubKey (flags : Flags) (_coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  ∃ (d k r s : Nat) (hashType : UInt8) (pubkey : List UInt8),
    0 < k ∧ k < groupOrder ∧
    parseSec1 pubkey = some (Point.smul d Point.generator) ∧
    coin.output.scriptPubKey.code.val = pushEncoding pubkey ++ [0xac] ∧
    input.scriptSig.code.val = pushEncoding (Der.encode r s ++ [hashType]) ∧
    (flags.witness = true → tx.inputWitness i = []) ∧
    Ecdsa.sign d k (natOfBytes (Sighash.legacy (pushEncoding pubkey ++ [0xac]) tx i
      hashType.toUInt32).bytes) = some (r, s)

/-- Input `input` (index `i` of `tx`) spending `coin` is a bare m-of-n
multisig spend: the hypotheses of `scriptCheck_multisig` hold for some keys,
signatures and signing keys. -/
def SignedMultisig (flags : Flags) (_coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  ∃ keys sigs chosen : List (List UInt8),
    1 ≤ sigs.length ∧ keys.length ≤ 16 ∧ (∀ key ∈ keys, key.length ≤ 75) ∧
    coin.output.scriptPubKey.code.val = multisigScript sigs.length keys ∧
    input.scriptSig.code.val = ([] :: sigs).flatMap pushEncoding ∧
    (flags.witness = true → tx.inputWitness i = []) ∧
    chosen.Sublist keys ∧
    List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) tx i hashType.toUInt32) sigs chosen ∧
    ∀ sig ∈ sigs, sig ∉ keys

/-- Input `input` (index `i` of `tx`) spending `coin` is a P2SH m-of-n
multisig spend: the hypotheses of `scriptCheck_payToScriptHashMultisig`
hold for some keys, signatures and signing keys. -/
def SignedPayToScriptHashMultisig (flags : Flags) (_coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop :=
  ∃ keys sigs chosen : List (List UInt8),
    1 ≤ sigs.length ∧ keys.length ≤ 16 ∧ (∀ key ∈ keys, key.length ≤ 75) ∧
    (multisigScript sigs.length keys).length ≤ 520 ∧
    coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++ Hash160.hash160 (multisigScript sigs.length keys) ++ [0x87] ∧
    input.scriptSig.code.val =
      ([] :: sigs ++ [multisigScript sigs.length keys]).flatMap pushEncoding ∧
    (flags.witness = true → tx.inputWitness i = []) ∧
    chosen.Sublist keys ∧
    List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.legacy (multisigScript sigs.length keys) tx i hashType.toUInt32) sigs chosen ∧
    ∀ sig ∈ sigs, sig ∉ keys

/-- Input `input` (index `i` of `tx`) spending `coin` is a P2WSH m-of-n
multisig spend: the hypotheses of
`scriptCheck_payToWitnessScriptHashMultisig` hold for some keys, signatures
and signing keys. -/
def SignedPayToWitnessScriptHashMultisig (_flags : Flags) (_coins : List Coin) (i : Nat)
    (tx : Tx) (input : TxIn) (coin : Coin) : Prop :=
  ∃ keys sigs chosen : List (List UInt8),
    1 ≤ sigs.length ∧ keys.length ≤ 16 ∧ (∀ key ∈ keys, key.length ≤ 75) ∧
    castToBool (Sha256.sha256 (multisigScript sigs.length keys)) = true ∧
    coin.output.scriptPubKey.code.val =
      [0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys) ∧
    input.scriptSig.code.val = [] ∧
    tx.inputWitness i = [] :: sigs ++ [multisigScript sigs.length keys] ∧
    chosen.Sublist keys ∧
    List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) coin.output.value tx i
        hashType.toUInt32) sigs chosen

/-- Input `input` (index `i` of `tx`) spending `coin` is a P2SH-P2WSH
m-of-n multisig spend: WITNESS implies P2SH, and the hypotheses of
`scriptCheck_payToScriptHashWitnessScriptHashMultisig` hold for some keys,
signatures and signing keys. -/
def SignedPayToScriptHashWitnessScriptHashMultisig (flags : Flags) (_coins : List Coin)
    (i : Nat) (tx : Tx) (input : TxIn) (coin : Coin) : Prop :=
  (flags.witness = true → flags.p2sh = true) ∧
  ∃ keys sigs chosen : List (List UInt8),
    1 ≤ sigs.length ∧ keys.length ≤ 16 ∧ (∀ key ∈ keys, key.length ≤ 75) ∧
    castToBool (Sha256.sha256 (multisigScript sigs.length keys)) = true ∧
    coin.output.scriptPubKey.code.val =
      [0xa9, 0x14] ++
        Hash160.hash160 ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) ++
        [0x87] ∧
    input.scriptSig.code.val =
      pushEncoding ([0x00, 0x20] ++ Sha256.sha256 (multisigScript sigs.length keys)) ∧
    tx.inputWitness i = [] :: sigs ++ [multisigScript sigs.length keys] ∧
    chosen.Sublist keys ∧
    List.Forall₂ (EcdsaSigned fun hashType =>
      Sighash.witnessV0 (multisigScript sigs.length keys) coin.output.value tx i
        hashType.toUInt32) sigs chosen

/-! ## Signed inputs -/

/-- Input `i` of `tx` is signed under `flags` with the coin list `coins`:
the coin list has one coin per input, and input `i` and coin `i` exist and
satisfy one of the eleven per-type hypothesis bundles. -/
def SignedInput (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx) : Prop :=
  coins.length = tx.body.inputs.val.length ∧
  ∃ input coin, tx.body.inputs.val[i]? = some input ∧ coins[i]? = some coin ∧
    (SignedKeyPath flags coins i tx input coin ∨
      SignedSingleKeyTapscript flags coins i tx input coin ∨
      SignedThresholdTapscript flags coins i tx input coin ∨
      SignedPayToPubKeyHash flags coins i tx input coin ∨
      SignedPayToWitnessPubKeyHash flags coins i tx input coin ∨
      SignedPayToScriptHashWitnessPubKeyHash flags coins i tx input coin ∨
      SignedPayToPubKey flags coins i tx input coin ∨
      SignedMultisig flags coins i tx input coin ∨
      SignedPayToScriptHashMultisig flags coins i tx input coin ∨
      SignedPayToWitnessScriptHashMultisig flags coins i tx input coin ∨
      SignedPayToScriptHashWitnessScriptHashMultisig flags coins i tx input coin)

/-- An input that is `SignedInput` under `flags` passes `scriptCheck` under
`flags`. -/
theorem SignedInput.scriptCheck {flags : Flags} {coins : List Coin} {i : Nat} {tx : Tx}
    (h : SignedInput flags coins i tx) : Script.scriptCheck flags coins i tx = true := by
  obtain ⟨hlen, input, coin, hinput, hcoin, h⟩ := h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨hw, ht, d', k, merkleRoot, odd, q, hashType, element, sig, sighash, hd0, hdn, htweak,
      hscriptSig, hscriptPubKey, hwitness, hsplit, hsighash, hsig⟩ := h
    exact scriptCheck_keyPath_tweakSecKey hw ht hd0 hdn htweak hlen hinput hscriptSig hcoin
      hscriptPubKey hwitness hsplit hsighash hsig
  · obtain ⟨hw, ht, d', d, k, script, path, odd, q, hashType, element, sig, sighash, hscript,
      hd0, hdn, hpath, hdepth, htweak, hscriptSig, hscriptPubKey, hwitness, hsplit, hsighash,
      hsig⟩ := h
    exact scriptCheck_singleKeyTapscript hw ht hscript hd0 hdn hpath hdepth htweak hlen hinput
      hscriptSig hcoin hscriptPubKey hwitness hsplit hsighash hsig
  · obtain ⟨hw, ht, d', script, first, pairs, k, path, odd, q, hscript, hk1, hk16, hn, hkeys,
      hsigned, hcount, hd0, hdn, hpath, hdepth, htweak, hscriptSig, hscriptPubKey,
      hwitness⟩ := h
    exact scriptCheck_thresholdTapscript hw ht hscript hk1 hk16 hn hkeys hsigned hcount hd0 hdn
      hpath hdepth htweak hlen hinput hscriptSig hcoin hscriptPubKey hwitness
  · obtain ⟨d, k, r, s, hashType, pubkey, hk0, hkn, hpk, hscriptPubKey, hscriptSig, hwitness,
      hsign, hne⟩ := h
    exact scriptCheck_payToPubKeyHash flags hk0 hkn hpk hlen hinput hcoin hscriptPubKey
      hscriptSig hwitness hsign hne
  · obtain ⟨d, k, r, s, hashType, pubkey, hk0, hkn, hpk, htrue, hscriptPubKey, hscriptSig,
      hwitness, hsign⟩ := h
    exact scriptCheck_payToWitnessPubKeyHash flags hk0 hkn hpk htrue hlen hinput hcoin
      hscriptPubKey hscriptSig hwitness hsign
  · obtain ⟨hflags, d, k, r, s, hashType, pubkey, hk0, hkn, hpk, htrue, hscriptPubKey,
      hscriptSig, hwitness, hsign⟩ := h
    exact scriptCheck_payToScriptHashWitnessPubKeyHash flags hflags hk0 hkn hpk htrue hlen
      hinput hcoin hscriptPubKey hscriptSig hwitness hsign
  · obtain ⟨d, k, r, s, hashType, pubkey, hk0, hkn, hpk, hscriptPubKey, hscriptSig, hwitness,
      hsign⟩ := h
    exact scriptCheck_payToPubKey flags hk0 hkn hpk hlen hinput hcoin hscriptPubKey hscriptSig
      hwitness hsign
  · obtain ⟨keys, sigs, chosen, hm0, hn, hkeys, hscriptPubKey, hscriptSig, hwitness, hsub, hrel,
      hne⟩ := h
    exact scriptCheck_multisig flags hm0 hn hkeys hlen hinput hcoin hscriptPubKey hscriptSig
      hwitness hsub hrel hne
  · obtain ⟨keys, sigs, chosen, hm0, hn, hkeys, hredeem, hscriptPubKey, hscriptSig, hwitness,
      hsub, hrel, hne⟩ := h
    exact scriptCheck_payToScriptHashMultisig flags hm0 hn hkeys hredeem hlen hinput hcoin
      hscriptPubKey hscriptSig hwitness hsub hrel hne
  · obtain ⟨keys, sigs, chosen, hm0, hn, hkeys, htrue, hscriptPubKey, hscriptSig, hwitness,
      hsub, hrel⟩ := h
    exact scriptCheck_payToWitnessScriptHashMultisig flags hm0 hn hkeys htrue hlen hinput hcoin
      hscriptPubKey hscriptSig hwitness hsub hrel
  · obtain ⟨hflags, keys, sigs, chosen, hm0, hn, hkeys, htrue, hscriptPubKey, hscriptSig,
      hwitness, hsub, hrel⟩ := h
    exact scriptCheck_payToScriptHashWitnessScriptHashMultisig flags hflags hm0 hn hkeys htrue
      hlen hinput hcoin hscriptPubKey hscriptSig hwitness hsub hrel

/-! ## The block -/

/-- A block passes the `ConnectBlock` script rule at `height` under the
parameters `p` with the coin lists `spentCoins` when there is one coin list
per transaction and every input of every non-coinbase transaction, paired
with its coin list, is `SignedInput` under the flags the rule selects for
the block's height and header hash. -/
theorem connectBlockScriptsRule_holds_of_forall_signedInput (p : ScriptFlagParams)
    (height : Nat) {spentCoins : List (List Coin)} {block : Block}
    (hlen : spentCoins.length = block.txs.val.length)
    (hsigned : ∀ coins tx, (coins, tx) ∈ spentCoins.zip block.txs.val → ¬ tx.Coinbase →
      ∀ i < tx.body.inputs.val.length,
        SignedInput (p.blockScriptFlags height block.header.hash) coins i tx) :
    (connectBlockScriptsRule p height).Holds (spentCoins, block) :=
  connectBlockScriptsRule_holds_of_forall_scriptCheck p height hlen
    fun coins tx hmem hcoinbase i hi => (hsigned coins tx hmem hcoinbase i hi).scriptCheck

end BtcLean.Script
