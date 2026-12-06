import BtcLean.Script.Spend.KeyPathSpend
/-!
  # A Taproot key-path spend through `scriptCheck`

  Concrete instances of `scriptCheck_keyPath_tweakSecKey`
  (`BtcLean/Script/Spend/KeyPathSpend.lean`). Each case builds a one-input
  SegWit transaction spending the output `OP_1 <q>`, where `q` is the output
  key `tweakPubKey` computes for an internal secret key and a merkle root,
  signs the input's BIP341 signature hash with `tweakSecKey`, and puts the
  signature (64 bytes, or 65 with an explicit hash-type byte) in the
  witness.

  For each case the file checks two things on the finished transaction:
  that every hypothesis of `scriptCheck_keyPath_tweakSecKey` holds (so the
  hypotheses are satisfiable), and the verdict `scriptCheck` returns under
  every consensus flag. A signature with one bit flipped, a 65-byte form
  with hash type `0x00`, and the signature hash of the wrong hash type fail.

  Each `#guard` runs at build time.
-/

namespace Tests.KeyPathSpend

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point

set_option linter.hashCommand false

/-- How a test case changes the honest witness. -/
inductive Mutation where
  /-- The honest signature. -/
  | none
  /-- The last byte of the signature with its low bit flipped. -/
  | flipBit
  /-- The signature hash of the hash type in the witness plus one. -/
  | wrongHashType
  deriving DecidableEq

/-- The one-input transaction spending the key-path output of the internal
secret key `d'` and the merkle root `root`, signed with the nonce `k` for the
hash type `hashType` (`none` for the 64-byte SIGHASH_DEFAULT form) and
changed as `mutation` says. Returns whether the hypotheses of
`scriptCheck_keyPath_tweakSecKey` hold for it, and the `scriptCheck` verdict
under every consensus flag. -/
def spend (d' k : Nat) (root : List UInt8) (hashType : Option UInt8) (mutation : Mutation) :
    Option (Bool × Bool) := do
  let (_, q) ← Taproot.tweakPubKey (serializeXOnly (smul d' generator)) root
  let scriptPubKey ← CountedList.ofList? (0x51 :: 0x20 :: q)
  let coin : Coin := ⟨⟨100000, ⟨scriptPubKey⟩⟩, ⟨800000, false⟩⟩
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let input : TxIn := ⟨⟨0, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  let inputs ← CountedList.ofList? [input]
  let outputs ← CountedList.ofList? [(⟨90000, ⟨payout⟩⟩ : TxOut)]
  let unsigned ← Tx.legacy? ⟨2, inputs, outputs, 0⟩
  let ht := hashType.getD 0
  let signedType := if mutation = .wrongHashType then ht + 1 else ht
  let sighash ← Sighash.taproot [coin.output] unsigned 0 signedType none none
  let sig ← Schnorr.signWithNonce (Taproot.tweakSecKey d' root) k sighash.bytes
  let sig := if mutation = .flipBit then sig.dropLast ++ [sig.getLast! ^^^ 1] else sig
  let element := match hashType with
    | none => sig
    | some h => sig ++ [h]
  let elementBytes ← CountedList.ofList? element
  let stack ← CountedList.ofList? [elementBytes]
  let segwitInputs ← CountedList.ofList? [SegwitInput.mk input stack]
  if hw : ∃ i, i ∈ segwitInputs.val ∧ i.witness.NonEmpty then
    let tx := Tx.segwit 2 segwitInputs outputs 0 hw
    let coins := [coin]
    let hypotheses :=
      decide (0 < d') && decide (d' < groupOrder) &&
      coins.length == tx.body.inputs.val.length &&
      (tx.body.inputs.val[0]?.map (·.scriptSig.code.val)) == some [] &&
      (coins[0]?.map (·.output.scriptPubKey.code.val)) == some (0x51 :: 0x20 :: q) &&
      tx.inputWitness 0 == [element] &&
      match SpendContext.schnorrHashType element with
      | some (h, body) =>
        match Sighash.taproot (coins.map Coin.output) tx 0 h none none with
        | some digest =>
          Schnorr.signWithNonce (Taproot.tweakSecKey d' root) k digest.bytes == some body
        | none => false
      | none => false
    pure (hypotheses, scriptCheck Flags.all coins 0 tx)
  else none

/-- A 32-byte merkle root. -/
def someRoot : List UInt8 := List.replicate 32 0xab

-- SIGHASH_DEFAULT, 64 bytes: the hypotheses hold and the spend passes.
#guard spend 3 7 [] none .none == some (true, true)
#guard spend 3 7 someRoot none .none == some (true, true)
#guard spend (groupOrder - 1) 12345 someRoot none .none == some (true, true)

-- Explicit hash types, 65 bytes: SIGHASH_ALL, SIGHASH_NONE, SIGHASH_SINGLE,
-- and SIGHASH_ALL | SIGHASH_ANYONECANPAY.
#guard spend 3 7 someRoot (some 0x01) .none == some (true, true)
#guard spend 5 11 [] (some 0x02) .none == some (true, true)
#guard spend 5 11 someRoot (some 0x03) .none == some (true, true)
#guard spend 3 7 someRoot (some 0x81) .none == some (true, true)

-- A flipped bit in the signature: the hypotheses fail, and so does the spend.
#guard spend 3 7 someRoot none .flipBit == some (false, false)
#guard spend 3 7 someRoot (some 0x01) .flipBit == some (false, false)

-- The 65-byte form with hash type 0x00 is rejected, even with an honest
-- SIGHASH_DEFAULT signature body.
#guard spend 3 7 someRoot (some 0x00) .none == some (false, false)

-- A signature over the signature hash of another hash type fails.
#guard spend 3 7 someRoot (some 0x01) .wrongHashType == some (false, false)

end Tests.KeyPathSpend
