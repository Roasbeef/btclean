import BtcLean.Script.Spend.P2wpkhSpend
/-!
  # P2WPKH spends, native and P2SH-wrapped, through `scriptCheck`

  Concrete instances of `scriptCheck_payToWitnessPubKeyHash` and
  `scriptCheck_payToScriptHashWitnessPubKeyHash`
  (`BtcLean/Script/Spend/P2wpkhSpend.lean`). Each case builds a two-input
  SegWit transaction whose input `index` spends a P2WPKH output (native, or
  wrapped in P2SH) of the public key of a secret key, signs that input's
  BIP143 signature hash with `Ecdsa.sign` and a fixed nonce, and puts
  `<sig || hashType> <pubkey>` in its witness.

  For each case the file checks that every hypothesis of the theorem holds
  for the given flags (so the hypotheses are satisfiable), and the verdict
  `scriptCheck` returns under those flags. The cases cover compressed and
  uncompressed keys (WITNESS_PUBKEYTYPE is policy), the hash types
  SIGHASH_ALL, NONE, SINGLE and ANYONECANPAY, every flag on and every flag
  off. A flipped signature bit, a signature over the wrong amount, and a
  signature over the hash of another hash type fail with WITNESS on; the
  wrapped spend under WITNESS without P2SH fails, and the hypothesis that
  WITNESS implies P2SH fails with it.

  Each `#guard` runs at build time.
-/

namespace Tests.P2wpkhSpend

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point

set_option linter.hashCommand false

/-- How a test case changes the honest spend. -/
inductive Mutation where
  /-- The honest signature. -/
  | none
  /-- The last byte of the DER signature with its low bit flipped. -/
  | flipBit
  /-- The signature over the signature hash for the coin's value plus one. -/
  | wrongAmount
  /-- The signature over the signature hash of the hash type plus one. -/
  | wrongHashType
  deriving DecidableEq

/-- WITNESS on and P2SH off: a flag set no block uses. -/
def witnessWithoutP2sh : Flags := { Flags.all with p2sh := false }

/-- The SEC1 encoding of `d·G`, compressed or not. -/
def pubKey (compressed : Bool) (d : Nat) : List UInt8 :=
  if compressed then serializeCompressed (smul d generator)
  else serializeUncompressed (smul d generator)

/-- The key-hash script, the BIP143 script code of a P2WPKH spend. -/
def keyHashCode (pubkey : List UInt8) : List UInt8 :=
  [0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]

/-- The scriptPubKey and scriptSig of a P2WPKH spend: native, or wrapped in
P2SH. -/
def template (wrapped : Bool) (pubkey : List UInt8) : List UInt8 × List UInt8 :=
  if wrapped then
    ([0xa9, 0x14] ++ Hash160.hash160 (payToScriptHashWitnessRedeemScript pubkey) ++ [0x87],
      pushEncoding (payToScriptHashWitnessRedeemScript pubkey))
  else ([0x00, 0x14] ++ Hash160.hash160 pubkey, [])

/-- A two-input SegWit transaction, both inputs spending P2WPKH coins (input
`index` in the form `wrapped` says), input `index` signed with the secret
key `d` and the nonce `k` for `hashType` and changed as `mutation` says.
Returns whether the hypotheses of the theorem for that form hold for input
`index` under `flags`, and its `scriptCheck` verdict under `flags`. -/
def spend (flags : Flags) (wrapped compressed : Bool) (d k : Nat) (hashType : UInt8)
    (index : Nat) (mutation : Mutation) : Option (Bool × Bool) := do
  let pubkey := pubKey compressed d
  let (spk, scriptSigBytes) := template wrapped pubkey
  let otherKey := pubKey true 99
  let value : UInt64 := 100000
  let coins ← (List.range 2).mapM fun j => do
    let code ← CountedList.ofList? (if j = index then spk else (template false otherKey).1)
    pure (⟨⟨value, ⟨code⟩⟩, ⟨800000, false⟩⟩ : Coin)
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let outputs ← CountedList.ofList?
    ((List.range 2).map fun _ => (⟨40000, ⟨payout⟩⟩ : TxOut))
  let scriptSig ← CountedList.ofList? scriptSigBytes
  let inputs : List TxIn := (List.range 2).map fun j =>
    let code : Script := if j = index then ⟨scriptSig⟩ else ⟨⟨[], by decide⟩⟩
    ⟨⟨0, UInt32.ofNat j⟩, code, 0xffffffff⟩
  let counted ← CountedList.ofList? inputs
  let unsigned ← Tx.legacy? ⟨2, counted, outputs, 0⟩
  let signedType := if mutation = .wrongHashType then hashType + 1 else hashType
  let signedValue := if mutation = .wrongAmount then value + 1 else value
  let digest := Sighash.witnessV0 (keyHashCode pubkey) signedValue unsigned index
    signedType.toUInt32
  let (r, s) ← Ecdsa.sign d k (natOfBytes digest.bytes)
  let der := Der.encode r s
  let der := if mutation = .flipBit then der.dropLast ++ [der.getLast! ^^^ 1] else der
  let sig := der ++ [hashType]
  let sigElement ← CountedList.ofList? sig
  let keyElement ← CountedList.ofList? pubkey
  let filler ← CountedList.ofList? [0x01]
  let witnesses ← (List.range 2).mapM fun j =>
    CountedList.ofList? (if j = index then [sigElement, keyElement] else [filler, filler])
  let segwitInputs ← CountedList.ofList? (List.zipWith SegwitInput.mk inputs witnesses)
  if hw : ∃ i, i ∈ segwitInputs.val ∧ i.witness.NonEmpty then
    let tx := Tx.segwit 2 segwitInputs outputs 0 hw
    let hypotheses :=
      (!wrapped || !flags.witness || flags.p2sh) &&
      decide (0 < k) && decide (k < groupOrder) &&
      parseSec1 pubkey == some (smul d generator) &&
      castToBool (Hash160.hash160 pubkey) &&
      coins.length == tx.body.inputs.val.length &&
      (coins[index]?.map (·.output.scriptPubKey.code.val)) == some spk &&
      (tx.body.inputs.val[index]?.map (·.scriptSig.code.val)) == some scriptSigBytes &&
      tx.inputWitness index == [sig, pubkey] &&
      (match coins[index]? with
        | some coin =>
          match Ecdsa.sign d k (natOfBytes (Sighash.witnessV0 (keyHashCode pubkey)
              coin.output.value tx index hashType.toUInt32).bytes) with
          | some (r', s') => sig == Der.encode r' s' ++ [hashType]
          | none => false
        | none => false)
    pure (hypotheses, scriptCheck flags coins index tx)
  else none

-- Native P2WPKH: compressed and uncompressed keys, every hash type.
#guard spend Flags.all false true 3 7 0x01 0 .none == some (true, true)
#guard spend Flags.all false false 3 7 0x01 1 .none == some (true, true)
#guard spend Flags.all false true (groupOrder - 1) 12345 0x02 0 .none == some (true, true)
#guard spend Flags.all false true 5 11 0x03 1 .none == some (true, true)
#guard spend Flags.all false false 5 11 0x81 0 .none == some (true, true)
#guard spend Flags.none false true 3 7 0x01 0 .none == some (true, true)

-- P2SH-wrapped P2WPKH.
#guard spend Flags.all true true 3 7 0x01 0 .none == some (true, true)
#guard spend Flags.all true false 3 7 0x01 1 .none == some (true, true)
#guard spend Flags.all true true 5 11 0x03 1 .none == some (true, true)
#guard spend Flags.all true true 5 11 0x82 0 .none == some (true, true)
#guard spend Flags.none true true 3 7 0x01 0 .none == some (true, true)

-- A flipped bit, the wrong amount, another hash type: the hypotheses fail,
-- and so does the spend under WITNESS.
#guard spend Flags.all false true 3 7 0x01 0 .flipBit == some (false, false)
#guard spend Flags.all false true 3 7 0x01 0 .wrongAmount == some (false, false)
#guard spend Flags.all true true 3 7 0x01 0 .wrongHashType == some (false, false)
#guard spend Flags.all true true 3 7 0x01 1 .wrongAmount == some (false, false)

-- The wrapped spend under WITNESS without P2SH: the witness is unexpected.
-- The native spend does not depend on P2SH.
#guard spend witnessWithoutP2sh true true 3 7 0x01 0 .none == some (false, false)
#guard spend witnessWithoutP2sh false true 3 7 0x01 0 .none == some (true, true)

end Tests.P2wpkhSpend
