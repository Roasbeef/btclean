import BtcLean.Script.Spend.P2pkhSpend
/-!
  # A P2PKH spend through `scriptCheck`

  Concrete instances of `scriptCheck_payToPubKeyHash`
  (`BtcLean/Script/Spend/P2pkhSpend.lean`). Each case builds a two-input
  transaction whose input `index` spends the P2PKH output of the public key
  of a secret key, signs that input's legacy signature hash with
  `Ecdsa.sign` and a fixed nonce, and puts `<sig || hashType> <pubkey>` in
  its scriptSig.

  For each case the file checks two things on the finished transaction:
  that every hypothesis of `scriptCheck_payToPubKeyHash` holds (so the
  hypotheses are satisfiable), and the verdict `scriptCheck` returns with
  every consensus flag on and with every flag off. The cases cover
  compressed and uncompressed keys, the hash types SIGHASH_ALL, NONE, SINGLE
  and ANYONECANPAY, and SIGHASH_SINGLE on an input with no output of the
  same index (whose legacy signature hash is the constant one). A signature
  with one bit flipped, a signature over the hash of another hash type, a
  key that is not the signer's, and a non-empty witness under WITNESS fail.
  The high-S twin `(r, n - s)` of an honest signature passes `scriptCheck`
  although it is not what `Ecdsa.sign` returns: LOW_S is policy.

  Each `#guard` runs at build time.
-/

namespace Tests.P2pkhSpend

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point

set_option linter.hashCommand false

/-- How a test case changes the honest spend. -/
inductive Mutation where
  /-- The honest signature. -/
  | none
  /-- The last byte of the DER signature with its low bit flipped. -/
  | flipBit
  /-- The signature over the signature hash of the hash type plus one. -/
  | wrongHashType
  /-- The scriptPubKey and scriptSig use the key of the secret key plus one. -/
  | wrongKey
  /-- The input carries a one-element witness. -/
  | witness
  /-- The signature `(r, n - s)` in place of `(r, s)`. -/
  | highS
  deriving DecidableEq

/-- The SEC1 encoding of `d·G`, compressed or not. -/
def pubKey (compressed : Bool) (d : Nat) : List UInt8 :=
  if compressed then serializeCompressed (smul d generator)
  else serializeUncompressed (smul d generator)

/-- The P2PKH scriptPubKey of a public key. -/
def p2pkh (pubkey : List UInt8) : List UInt8 :=
  [0x76, 0xa9, 0x14] ++ Hash160.hash160 pubkey ++ [0x88, 0xac]

/-- The transaction with the given inputs and outputs: in legacy form, or,
when `withWitness` is set, in SegWit form with the one-element witness
`[[0x01]]` on input `index`. -/
def finish (inputs : List TxIn) (outputs : CountedList TxOut) (index : Nat)
    (withWitness : Bool) : Option Tx := do
  if withWitness then
    let element ← CountedList.ofList? [0x01]
    let witnesses ← (List.range inputs.length).mapM fun j =>
      CountedList.ofList? (if j = index then [element] else [])
    let segwitInputs ← CountedList.ofList? (List.zipWith SegwitInput.mk inputs witnesses)
    if hw : ∃ i, i ∈ segwitInputs.val ∧ i.witness.NonEmpty then
      pure (Tx.segwit 1 segwitInputs outputs 0 hw)
    else none
  else
    let counted ← CountedList.ofList? inputs
    Tx.legacy? ⟨1, counted, outputs, 0⟩

/-- A two-input transaction with `outputCount` outputs, both inputs spending
P2PKH coins, input `index` signed with the secret key `d` and the nonce `k`
for `hashType`, and changed as `mutation` says. Returns whether the
hypotheses of `scriptCheck_payToPubKeyHash` hold for input `index`, and its
`scriptCheck` verdict with every consensus flag on and with every flag
off. -/
def spend (compressed : Bool) (d k : Nat) (hashType : UInt8) (index outputCount : Nat)
    (mutation : Mutation) : Option (Bool × Bool × Bool) := do
  let keyOwner := if mutation = .wrongKey then d + 1 else d
  let pubkey := pubKey compressed keyOwner
  let other := pubKey true 99
  let spks := (List.range 2).map fun j => if j = index then p2pkh pubkey else p2pkh other
  let coins ← spks.mapM fun spk => do
    let code ← CountedList.ofList? spk
    pure (⟨⟨100000, ⟨code⟩⟩, ⟨800000, false⟩⟩ : Coin)
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let outputs ← CountedList.ofList?
    ((List.range outputCount).map fun _ => (⟨40000, ⟨payout⟩⟩ : TxOut))
  let unsignedInputs : List TxIn := (List.range 2).map fun j =>
    ⟨⟨0, UInt32.ofNat j⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  let inputs ← CountedList.ofList? unsignedInputs
  let unsigned ← Tx.legacy? ⟨1, inputs, outputs, 0⟩
  let signedType := if mutation = .wrongHashType then hashType + 1 else hashType
  let digest := Sighash.legacy (p2pkh pubkey) unsigned index signedType.toUInt32
  let (r, s) ← Ecdsa.sign d k (natOfBytes digest.bytes)
  let s := if mutation = .highS then groupOrder - s else s
  let der := Der.encode r s
  let der := if mutation = .flipBit then der.dropLast ++ [der.getLast! ^^^ 1] else der
  let sig := der ++ [hashType]
  let scriptSig ← CountedList.ofList? (pushEncoding sig ++ pushEncoding pubkey)
  let signedInputs : List TxIn := (List.range 2).map fun j =>
    let code : Script := if j = index then ⟨scriptSig⟩ else ⟨⟨[], by decide⟩⟩
    ⟨⟨0, UInt32.ofNat j⟩, code, 0xffffffff⟩
  let tx ← finish signedInputs outputs index (mutation = .witness)
  let checkHypotheses (flags : Flags) : Bool :=
    decide (0 < k) && decide (k < groupOrder) &&
    parseSec1 pubkey == some (smul d generator) &&
    coins.length == tx.body.inputs.val.length &&
    (tx.body.inputs.val[index]?.map (·.scriptSig.code.val)) ==
      some (pushEncoding sig ++ pushEncoding pubkey) &&
    (coins[index]?.map (·.output.scriptPubKey.code.val)) == some (p2pkh pubkey) &&
    (!flags.witness || tx.inputWitness index == []) &&
    (match Ecdsa.sign d k (natOfBytes
        (Sighash.legacy (p2pkh pubkey) tx index hashType.toUInt32).bytes) with
      | some (r', s') => sig == Der.encode r' s' ++ [hashType]
      | none => false) &&
    sig != Hash160.hash160 pubkey
  pure (checkHypotheses Flags.all, scriptCheck Flags.all coins index tx,
    scriptCheck Flags.none coins index tx)

-- Compressed and uncompressed keys, SIGHASH_ALL, on either input.
#guard spend true 3 7 0x01 0 2 .none == some (true, true, true)
#guard spend false 3 7 0x01 1 2 .none == some (true, true, true)
#guard spend true (groupOrder - 1) 12345 0x01 1 2 .none == some (true, true, true)

-- SIGHASH_NONE, SIGHASH_SINGLE, SIGHASH_ALL | SIGHASH_ANYONECANPAY.
#guard spend true 5 11 0x02 0 2 .none == some (true, true, true)
#guard spend true 5 11 0x03 1 2 .none == some (true, true, true)
#guard spend false 5 11 0x81 0 2 .none == some (true, true, true)

-- SIGHASH_SINGLE on input 1 of a one-output transaction: the legacy
-- signature hash is the constant one, and the spend still passes.
#guard Sighash.legacy (p2pkh (pubKey true 5))
  (Tx.legacy ⟨1, ⟨[⟨⟨0, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩,
    ⟨⟨0, 1⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩], by decide⟩,
    ⟨[⟨40000, ⟨⟨[0x51], by decide⟩⟩⟩], by decide⟩, 0⟩ (by simp)) 1 3 == Sighash.one
#guard spend true 5 11 0x03 1 1 .none == some (true, true, true)

-- A flipped bit, a signature over another hash type, the wrong key: the
-- hypotheses fail, and so does the spend.
#guard spend true 3 7 0x01 0 2 .flipBit == some (false, false, false)
#guard spend true 3 7 0x01 0 2 .wrongHashType == some (false, false, false)
#guard spend true 3 7 0x01 1 2 .wrongKey == some (false, false, false)

-- A non-empty witness on a P2PKH input fails under WITNESS (and the
-- hypothesis for WITNESS fails); with every flag off it is ignored.
#guard spend true 3 7 0x01 0 2 .witness == some (false, false, true)

-- The high-S twin is not what `Ecdsa.sign` returns, but consensus accepts
-- it.
#guard spend true 3 7 0x01 0 2 .highS == some (false, true, true)

end Tests.P2pkhSpend
