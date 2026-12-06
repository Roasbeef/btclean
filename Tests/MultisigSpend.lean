import BtcLean.Script.Spend.MultisigSpend
/-!
  # m-of-n multisig spends, bare, P2SH, P2WSH and P2SH-P2WSH, through `scriptCheck`

  Concrete instances of `scriptCheck_multisig`,
  `scriptCheck_payToScriptHashMultisig`,
  `scriptCheck_payToWitnessScriptHashMultisig` and
  `scriptCheck_payToScriptHashWitnessScriptHashMultisig`
  (`BtcLean/Script/Spend/MultisigSpend.lean`). Each case builds a two-input
  transaction whose input `index` spends a multisig output (bare, P2SH,
  P2WSH or P2SH-P2WSH) of the public keys of a list of secret keys, signs that input's
  signature hash with `Ecdsa.sign` under the secret keys of the chosen
  signers, in key order, and puts `OP_0 <sig_1> … <sig_m>` (and the script,
  for P2SH and P2WSH) in its scriptSig or witness. The P2SH-P2WSH form puts
  the push of the redeem script `OP_0 <SHA256(script)>` in the scriptSig
  and the P2WSH witness in the witness.

  For each case the file checks that every hypothesis of the theorem for that
  form holds under the given flags, with the `EcdsaSigned` witnesses (secret
  key, nonce, hash type) the test used, and the verdict `scriptCheck`
  returns. The cases cover 1-of-1, 1-of-3, 2-of-3 with different signer
  choices, 3-of-3 and 3-of-5, compressed and uncompressed keys, several hash
  types, and every flag on and off. These fail with every flag on, and the
  hypotheses fail with them: a flipped bit in one signature, signatures in
  the wrong order, two signatures by the same key, a non-empty dummy (which
  only NULLDUMMY rejects), a P2WSH signature over the wrong amount, and a
  witness on a bare input. The P2SH-P2WSH spend also fails under the flag
  set with WITNESS on and P2SH off, which its theorem excludes.

  Each `#guard` runs at build time.
-/

namespace Tests.MultisigSpend

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point

set_option linter.hashCommand false

/-- How the output is paid. -/
inductive Form where
  /-- The multisig script is the scriptPubKey. -/
  | bare
  /-- The multisig script is a P2SH redeem script. -/
  | p2sh
  /-- The multisig script is a P2WSH witness script. -/
  | p2wsh
  /-- The multisig script is a P2WSH witness script, wrapped in P2SH. -/
  | p2shP2wsh
  deriving DecidableEq

/-- How a test case changes the honest spend. -/
inductive Mutation where
  /-- The honest signatures. -/
  | none
  /-- The last byte of the first DER signature with its low bit flipped. -/
  | flipBit
  /-- The signatures in reverse order. -/
  | reverseOrder
  /-- Every signature made by the first signer. -/
  | sameSigner
  /-- The dummy element is `[0x01]` instead of empty. -/
  | dummy
  /-- The signatures over the signature hash for the coin's value plus one. -/
  | wrongAmount
  /-- The input carries a one-element witness. -/
  | witness
  deriving DecidableEq

/-- WITNESS on and P2SH off: a flag set no block uses. -/
def witnessWithoutP2sh : Flags := { Flags.all with p2sh := false }

/-- The SEC1 encoding of `d·G`, compressed or not. -/
def pubKey (compressed : Bool) (d : Nat) : List UInt8 :=
  if compressed then serializeCompressed (smul d generator)
  else serializeUncompressed (smul d generator)

/-- The scriptPubKey, scriptSig and witness of a multisig spend in `form`
for `script`, with the stack items `items` (dummy and signatures). -/
def template (form : Form) (script : List UInt8) (items : List (List UInt8)) :
    List UInt8 × List UInt8 × List (List UInt8) :=
  match form with
  | .bare => (script, items.flatMap pushEncoding, [])
  | .p2sh => ([0xa9, 0x14] ++ Hash160.hash160 script ++ [0x87],
      (items ++ [script]).flatMap pushEncoding, [])
  | .p2wsh => ([0x00, 0x20] ++ Sha256.sha256 script, [], items ++ [script])
  | .p2shP2wsh =>
    ([0xa9, 0x14] ++ Hash160.hash160 ([0x00, 0x20] ++ Sha256.sha256 script) ++ [0x87],
      pushEncoding ([0x00, 0x20] ++ Sha256.sha256 script), items ++ [script])

/-- A two-input transaction, input `index` spending a multisig output in
`form` for the keys of the secret keys `secrets`, with `m` the number of
signers; the signers are the secret keys at the positions `signers`, which
sign with nonces `nonce + j` and the hash type `hashType`, changed as
`mutation` says. Returns whether the hypotheses of the theorem for `form`
hold for input `index` under `flags`, and its `scriptCheck` verdict under
`flags`. -/
def spend (flags : Flags) (form : Form) (compressed : Bool) (secrets signers : List Nat)
    (nonce : Nat) (hashType : UInt8) (index : Nat) (mutation : Mutation) :
    Option (Bool × Bool) := do
  let keys := secrets.map (pubKey compressed)
  let m := signers.length
  let script := multisigScript m keys
  let (spk, _, _) := template form script []
  let otherSpk := [0x51]
  let value : UInt64 := 100000
  let coins ← (List.range 2).mapM fun j => do
    let code ← CountedList.ofList? (if j = index then spk else otherSpk)
    pure (⟨⟨value, ⟨code⟩⟩, ⟨800000, false⟩⟩ : Coin)
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let outputs ← CountedList.ofList?
    ((List.range 2).map fun _ => (⟨40000, ⟨payout⟩⟩ : TxOut))
  let blank : List TxIn := (List.range 2).map fun j =>
    ⟨⟨0, UInt32.ofNat j⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  let blankCounted ← CountedList.ofList? blank
  let unsigned ← Tx.legacy? ⟨2, blankCounted, outputs, 0⟩
  let signedValue := if mutation = .wrongAmount then value + 1 else value
  let digest (tx : Tx) (amount : UInt64) (ht : UInt8) : Hash256 :=
    if form = .p2wsh ∨ form = .p2shP2wsh then Sighash.witnessV0 script amount tx index ht.toUInt32
    else Sighash.legacy script tx index ht.toUInt32
  -- The signer secret keys and nonces, as the test's `EcdsaSigned` witnesses.
  let signerSecrets := signers.filterMap fun j => secrets[j]?
  let signerSecrets := if mutation = .sameSigner then signerSecrets.map fun _ =>
      signerSecrets.headD 0 else signerSecrets
  let withNonces := signerSecrets.zipIdx.map fun (d, j) => (d, nonce + j)
  let sigs ← withNonces.mapM fun (d, k) => do
    let (r, s) ← Ecdsa.sign d k (natOfBytes (digest unsigned signedValue hashType).bytes)
    pure (Der.encode r s ++ [hashType])
  let sigs := if mutation = .flipBit then
      match sigs with
      | sig :: rest => (sig.dropLast.dropLast ++ [sig.dropLast.getLast! ^^^ 1, hashType]) :: rest
      | [] => []
    else sigs
  let sigs := if mutation = .reverseOrder then sigs.reverse else sigs
  let dummy : List UInt8 := if mutation = .dummy then [0x01] else []
  let (_, scriptSigBytes, witnessItems) := template form script (dummy :: sigs)
  let scriptSig ← CountedList.ofList? scriptSigBytes
  let inputs : List TxIn := (List.range 2).map fun j =>
    let code : Script := if j = index then ⟨scriptSig⟩ else ⟨⟨[], by decide⟩⟩
    ⟨⟨0, UInt32.ofNat j⟩, code, 0xffffffff⟩
  let witnessItems := if mutation = .witness then [[0x01]] else witnessItems
  let tx ← if witnessItems = [] then do
      let counted ← CountedList.ofList? inputs
      Tx.legacy? ⟨2, counted, outputs, 0⟩
    else do
      let elements ← witnessItems.mapM CountedList.ofList?
      let witnesses ← (List.range 2).mapM fun j =>
        CountedList.ofList? (if j = index then elements else [])
      let segwitInputs ← CountedList.ofList? (List.zipWith SegwitInput.mk inputs witnesses)
      if hw : ∃ i, i ∈ segwitInputs.val ∧ i.witness.NonEmpty then
        pure (Tx.segwit 2 segwitInputs outputs 0 hw)
      else none
  let chosen := signers.filterMap fun j => keys[j]?
  let (_, honestScriptSig, honestWitness) := template form script ([] :: sigs)
  let signedBy (sig key : List UInt8) (d k : Nat) : Bool :=
    decide (0 < k) && decide (k < groupOrder) && parseSec1 key == some (smul d generator) &&
    match Ecdsa.sign d k (natOfBytes (digest tx value hashType).bytes) with
    | some (r, s) => sig == Der.encode r s ++ [hashType]
    | none => false
  let related := sigs.length == chosen.length &&
    ((sigs.zip chosen).zip withNonces).all fun ((sig, key), (d, k)) => signedBy sig key d k
  let common :=
    decide (1 ≤ m) && decide (keys.length ≤ 16) && keys.all (fun key => decide (key.length ≤ 75)) &&
    coins.length == tx.body.inputs.val.length &&
    (coins[index]?.map (·.output.scriptPubKey.code.val)) == some spk &&
    (tx.body.inputs.val[index]?.map (·.scriptSig.code.val)) == some honestScriptSig &&
    chosen.isSublist keys && related
  let specific := match form with
    | .bare => (!flags.witness || tx.inputWitness index == []) &&
        sigs.all fun sig => !keys.contains sig
    | .p2sh => decide (script.length ≤ 520) &&
        (!flags.witness || tx.inputWitness index == []) &&
        sigs.all fun sig => !keys.contains sig
    | .p2wsh => castToBool (Sha256.sha256 script) && tx.inputWitness index == honestWitness
    | .p2shP2wsh => (!flags.witness || flags.p2sh) && castToBool (Sha256.sha256 script) &&
        tx.inputWitness index == honestWitness
  pure (common && specific, scriptCheck flags coins index tx)

-- Bare multisig: 1-of-1, 1-of-3 by the last key, 2-of-3, 3-of-3.
#guard spend Flags.all .bare true [3] [0] 7 0x01 0 .none == some (true, true)
#guard spend Flags.all .bare true [3, 5, 9] [2] 7 0x01 1 .none == some (true, true)
#guard spend Flags.all .bare true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)
#guard spend Flags.all .bare false [3, 5, 9] [1, 2] 11 0x02 1 .none == some (true, true)
#guard spend Flags.all .bare true [3, 5, 9] [0, 1, 2] 7 0x81 0 .none == some (true, true)
#guard spend Flags.none .bare true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)

-- P2SH multisig: 2-of-3 compressed and uncompressed, 3-of-5.
#guard spend Flags.all .p2sh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)
#guard spend Flags.all .p2sh false [3, 5, 9] [0, 1] 7 0x03 1 .none == some (true, true)
#guard spend Flags.all .p2sh true [3, 5, 9, 12, 20] [1, 3, 4] 13 0x01 0 .none ==
  some (true, true)
#guard spend Flags.none .p2sh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)
#guard spend witnessWithoutP2sh .p2sh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)

-- P2WSH multisig: 1-of-1, 2-of-3, 3-of-5, every flag off.
#guard spend Flags.all .p2wsh true [3] [0] 7 0x01 1 .none == some (true, true)
#guard spend Flags.all .p2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)
#guard spend Flags.all .p2wsh false [3, 5, 9] [1, 2] 7 0x82 1 .none == some (true, true)
#guard spend Flags.all .p2wsh true [3, 5, 9, 12, 20] [0, 2, 4] 13 0x01 0 .none ==
  some (true, true)
#guard spend Flags.none .p2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)

-- P2SH-P2WSH multisig: 1-of-1, 2-of-3, 3-of-5, every flag off, and the
-- flag set with P2SH on and WITNESS off.
#guard spend Flags.all .p2shP2wsh true [3] [0] 7 0x01 1 .none == some (true, true)
#guard spend Flags.all .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)
#guard spend Flags.all .p2shP2wsh false [3, 5, 9] [1, 2] 7 0x83 1 .none == some (true, true)
#guard spend Flags.all .p2shP2wsh true [3, 5, 9, 12, 20] [0, 2, 4] 13 0x01 0 .none ==
  some (true, true)
#guard spend Flags.none .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .none == some (true, true)
#guard spend { Flags.none with p2sh := true } .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .none ==
  some (true, true)

-- P2SH-P2WSH mutations: a flipped bit, the wrong order, one signer twice,
-- the wrong amount, a non-empty dummy. Each fails with its hypotheses.
#guard spend Flags.all .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .flipBit == some (false, false)
#guard spend Flags.all .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .reverseOrder ==
  some (false, false)
#guard spend Flags.all .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .sameSigner ==
  some (false, false)
#guard spend Flags.all .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .wrongAmount ==
  some (false, false)
#guard spend Flags.all .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .dummy == some (false, false)

-- WITNESS on and P2SH off: the wrapped witness is unexpected, so the spend
-- fails, and the theorem's flag hypothesis fails with it.
#guard spend witnessWithoutP2sh .p2shP2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .none ==
  some (false, false)

-- A flipped bit, the wrong order, one signer twice: the hypotheses fail, and
-- so does the spend.
#guard spend Flags.all .bare true [3, 5, 9] [0, 2] 7 0x01 0 .flipBit == some (false, false)
#guard spend Flags.all .p2sh true [3, 5, 9] [0, 2] 7 0x01 0 .reverseOrder ==
  some (false, false)
#guard spend Flags.all .p2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .sameSigner ==
  some (false, false)
#guard spend Flags.all .p2wsh true [3, 5, 9] [0, 2] 7 0x01 0 .wrongAmount ==
  some (false, false)

-- A non-empty dummy fails under NULLDUMMY and passes with every flag off;
-- the theorems fix the dummy as empty, so their hypotheses fail either way.
#guard spend Flags.all .bare true [3, 5, 9] [0, 2] 7 0x01 0 .dummy == some (false, false)
#guard spend Flags.none .bare true [3, 5, 9] [0, 2] 7 0x01 0 .dummy == some (false, true)
#guard spend Flags.all .p2sh true [3, 5, 9] [0, 2] 7 0x01 0 .dummy == some (false, false)

-- A witness on a bare input fails under WITNESS; with every flag off it is
-- ignored.
#guard spend Flags.all .bare true [3, 5, 9] [0, 2] 7 0x01 0 .witness == some (false, false)
#guard spend Flags.none .bare true [3, 5, 9] [0, 2] 7 0x01 0 .witness == some (true, true)

end Tests.MultisigSpend
