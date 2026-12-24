import BtcLean.Impl.ISA.Spend.TaprootRules

/-!
  # Taproot rules on concrete transactions

  Each case builds and signs a one-input transaction that spends a Taproot
  output by key path, or by the leaf `<key> OP_CHECKSIG` of a two-leaf tree.
  The matching rule in `BtcLean.Impl.ISA.Spend.TaprootRules` gives one side
  and `scriptCheck` the other. The rule's value is absent if one of its
  hypotheses fails on the finished transaction.

  Checked claims:
  * Honest spends pass on both paths, with and without an annex.
  * A damaged signature, commitment, control block or annex fails.
  * Leaf keys of 0, 1, 33 and 520 bytes stay in the domain. The last three
    accept any nonempty signature.
  * Without WITNESS or TAPROOT a damaged spend passes.
-/

namespace Tests.TaprootRules

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point
  BtcLean.Impl.ISA.Spend

set_option linter.hashCommand false

/-- One change to an honest spend. -/
inductive Change where
  /-- The honest spend. -/
  | none
  /-- The last signature byte has its low bit flipped. -/
  | flipBit
  /-- The signature is empty. -/
  | emptySignature
  /-- The control block has the other parity, or the output another key. -/
  | wrongCommitment
  /-- The control block is one byte short. -/
  | shortControl
  /-- The witness has an annex that the signature does not cover. -/
  | unsignedAnnex
  deriving DecidableEq

/-- An annex. -/
def annexBytes : List UInt8 := [0x50, 0x01, 0x02]

/-- A script that is one data push and OP_CHECKSIG, with its key. -/
def keyOf (script : List UInt8) : Option Token :=
  match Token.readAll script with
  | [key, ⟨0xac, []⟩] =>
    if ((Token.readAll script).map Token.byteSize).sum = script.length ∧
      key.opcode.toNat ≤ 78 ∧ key.data.length ≤ 520 then some key else none
  | _ => none

/-- The right side of the matching rule, computed from the finished input. -/
def rule (flags : Flags) (coins : List Coin) (tx : Tx) : Option Bool := do
  let input ← tx.body.inputs.val[0]?
  let coin ← coins[0]?
  guard (coins.length == tx.body.inputs.val.length && input.scriptSig.code.val == [])
  let program := coin.output.scriptPubKey.code.val.drop 2
  guard (program.length == 32 && coin.output.scriptPubKey.code.val == versionOneScript program)
  let ctx := inputSpend coins 0 tx
  let witness := tx.inputWitness 0
  let inner ← match Taproot.stripAnnex witness with
    | [signature] =>
      pure (spendVerdict (ctx.checkSchnorrSignature (Taproot.annex? witness) none signature
        program))
    | [signature, script, control] => do
      let key ← keyOf script
      guard ((Taproot.ControlBlock.parse control).all (·.leafVersion == tapscriptLeafVersion))
      pure (Taproot.verifyScriptPath program control script &&
        decide (signature.length ≤ 520) &&
        passes (tapscriptAnswer ctx (Taproot.annex? witness)
          (tapleafHash tapscriptLeafVersion script) signature key.data))
    | _ => failure
  pure (castToBool program && (!flags.witness || !flags.taproot || inner))

/-- Flip the low bit of the last byte. -/
def flipLast (bytes : List UInt8) : List UInt8 := bytes.modify (bytes.length - 1) (· ^^^ 1)

/-- The one-input transaction with this witness. -/
def build (witness : List (List UInt8)) : Option Tx := do
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let outputs ← CountedList.ofList? [(⟨90000, ⟨payout⟩⟩ : TxOut)]
  let input : TxIn := ⟨⟨0, 0⟩, ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  let items ← CountedList.ofList? (← witness.mapM CountedList.ofList?)
  let inputs ← CountedList.ofList? [SegwitInput.mk input items]
  if present : ∃ i, i ∈ inputs.val ∧ i.witness.NonEmpty then
    pure (Tx.segwit 2 inputs outputs 0 present)
  else none

/-- Spend a Taproot output with the leaf key `leafKey`, or by key path if
there is none. The secret key 5 signs the leaf and 3 is the internal key.
Returns the rule's value and the verdict of `scriptCheck`. -/
def spend (flags : Flags) (leafKey : Option (List UInt8)) (hashType : Option UInt8)
    (annex : Bool) (change : Change) : Option (Option Bool × Bool) := do
  let script := pushEncoding (leafKey.getD (serializeXOnly (smul 5 generator))) ++ [0xac]
  let path := [List.replicate 32 0x5a]
  let root := Taproot.merkleRootOfPath (Taproot.tapLeafHash tapscriptLeafVersion script) path
  let internalKey := serializeXOnly (smul 3 generator)
  let (odd, q) ← Taproot.tweakPubKey internalKey root
  let program := if change = .wrongCommitment ∧ leafKey.isNone then
    serializeXOnly (smul 9 generator) else q
  let code ← CountedList.ofList? (versionOneScript program)
  let coin : Coin := ⟨⟨100000, ⟨code⟩⟩, ⟨800000, false⟩⟩
  let unsigned ← build [[0x01]]
  let signedAnnex := if annex then some annexBytes else none
  let ext : Option Sighash.ScriptPathExtension := leafKey.map fun _ =>
    { tapleafHash := tapleafHash tapscriptLeafVersion script, keyVersion := 0,
      codeSeparatorPosition := 0xFFFFFFFF }
  let digest ← Sighash.taproot [coin.output] unsigned 0 (hashType.getD 0) signedAnnex ext
  let secret ← if leafKey.isSome then some 5 else Taproot.tweakSecKey 3 root
  let body ← Schnorr.signWithNonce secret 11 digest.bytes
  let body := if change = .flipBit then flipLast body else body
  let signature := if change = .emptySignature then [] else body ++ hashType.toList
  let parity := if change = .wrongCommitment then !odd else odd
  let control := Taproot.ControlBlock.build tapscriptLeafVersion parity internalKey path
  let control := if change = .shortControl then control.dropLast else control
  let reveal := if leafKey.isSome then [script, control] else []
  let last := if annex ∨ change = .unsignedAnnex then [annexBytes] else []
  let tx ← build ([signature] ++ reveal ++ last)
  pure (rule flags [coin] tx, scriptCheck flags [coin] 0 tx)

/-- The leaf key that belongs to the signer. -/
def signer : Option (List UInt8) := some (serializeXOnly (smul 5 generator))

/-- The hypotheses hold and both sides have the expected verdict. -/
def gives (flags : Flags) (leafKey : Option (List UInt8)) (hashType : Option UInt8)
    (annex : Bool) (change : Change) (expected : Bool) : Bool :=
  spend flags leafKey hashType annex change == some (some expected, expected)

-- Honest spends, with the default and an explicit hash type.
#guard gives Flags.all none none false .none true
#guard gives Flags.all none (some 0x01) true .none true
#guard gives Flags.all signer none false .none true
#guard gives Flags.all signer (some 0x81) true .none true

-- Damaged spends.
#guard gives Flags.all none none false .flipBit false
#guard gives Flags.all none none false .emptySignature false
#guard gives Flags.all none none false .wrongCommitment false
#guard gives Flags.all none none false .unsignedAnnex false
#guard gives Flags.all signer none false .flipBit false
#guard gives Flags.all signer none false .emptySignature false
#guard gives Flags.all signer none false .wrongCommitment false
#guard gives Flags.all signer none false .shortControl false
#guard gives Flags.all signer none false .unsignedAnnex false

-- An empty leaf key fails. A key of an unknown length accepts a signature
-- that verifies under no key, but not an empty one.
#guard gives Flags.all (some []) none false .none false
#guard [1, 33, 520].all fun n =>
  gives Flags.all (some (List.replicate n 0x42)) none false .flipBit true
#guard gives Flags.all (some (List.replicate 33 0x42)) none false .emptySignature false

-- Without either rule the Taproot check does not run.
#guard gives { Flags.all with taproot := false } none none false .flipBit true
#guard gives { Flags.all with taproot := false } signer none false .wrongCommitment true
#guard gives Flags.none signer none false .flipBit true

end Tests.TaprootRules
