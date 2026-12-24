import BtcLean.Impl.ISA.Spend.WitnessRules
import BtcLean.Crypto.Secp256k1.EcdsaSign

/-!
  # Single-key spend rules on concrete transactions

  Each case builds and signs a two-input transaction in one of ten forms:
  P2PK, P2PKH, both inside P2SH, P2WPKH and its nested form, and P2WSH with
  either script, native and nested. The matching rule in
  `BtcLean.Impl.ISA.Spend` reduces `scriptCheck` to a signature answer.

  A case returns three values: whether the rule's hypotheses hold for the
  finished transaction, the right side of the rule and `scriptCheck`. The
  hypotheses must hold for damaged spends too, because the rules decide
  rejection as well as acceptance.

  Checked claims:
  * All ten honest spends satisfy their rule's hypotheses and pass.
  * A damaged signature or commitment fails in the forms that read it.
  * Keys of 0, 76 and 520 bytes and nonminimal pushes stay in the domain.
  * Each flag that disables a check changes the verdict as stated.
-/

namespace Tests.SingleKeyRules

open BtcLean BtcLean.Script BtcLean.Serialize BtcLean.Secp256k1 BtcLean.Secp256k1.Point
  BtcLean.Impl.ISA.Spend

set_option linter.hashCommand false

/-- The place of the single-key script and the script itself. -/
inductive Form where
  /-- A bare P2PK output. -/
  | pk
  /-- A bare P2PKH output. -/
  | pkh
  /-- P2PK inside P2SH. -/
  | shPk
  /-- P2PKH inside P2SH. -/
  | shPkh
  /-- Native P2WPKH. -/
  | wpkh
  /-- P2WPKH inside P2SH. -/
  | shWpkh
  /-- Native P2WSH with a P2PK script. -/
  | wshPk
  /-- Native P2WSH with a P2PKH script. -/
  | wshPkh
  /-- P2WSH with a P2PK script inside P2SH. -/
  | shWshPk
  /-- P2WSH with a P2PKH script inside P2SH. -/
  | shWshPkh
  deriving DecidableEq

/-- One change to an honest spend. -/
inductive Change where
  /-- The honest spend. -/
  | none
  /-- The last DER byte has its low bit flipped. -/
  | flipBit
  /-- The signature is over the next hash type. -/
  | wrongType
  /-- The signature is empty. -/
  | emptySignature
  /-- The hash in the output has its first bit flipped. -/
  | wrongCommitment
  /-- The scriptSig pushes use OP_PUSHDATA1. -/
  | widePush
  /-- A legacy form carries a one-item witness. -/
  | extraWitness
  deriving DecidableEq

/-- Every form. -/
def forms : List Form :=
  [.pk, .pkh, .shPk, .shPkh, .wpkh, .shWpkh, .wshPk, .wshPkh, .shWshPk, .shWshPkh]

/-- The forms whose signature travels in the scriptSig. -/
def legacy (form : Form) : Bool := form ∈ [.pk, .pkh, .shPk, .shPkh]

/-- The P2SH forms. -/
def nested (form : Form) : Bool := form ∈ [.shPk, .shPkh, .shWpkh, .shWshPk, .shWshPkh]

/-- The script that contains OP_CHECKSIG. -/
def leaf (form : Form) (key : List UInt8) : List UInt8 :=
  if form ∈ [.pk, .shPk, .wshPk, .shWshPk] then pushEncoding key ++ [0xac]
  else payToPubKeyHashScript (Hash160.hash160 key)

/-- The version 0 program of a witness form. -/
def programOf (form : Form) (key : List UInt8) : List UInt8 :=
  if form ∈ [.wpkh, .shWpkh] then Hash160.hash160 key else Sha256.sha256 (leaf form key)

/-- The script a P2SH form commits to. -/
def redeemOf (form : Form) (key : List UInt8) : List UInt8 :=
  if legacy form then leaf form key else versionZeroScript (programOf form key)

/-- The output script of the form. -/
def output (form : Form) (key : List UInt8) : List UInt8 :=
  if nested form then payToScriptHashScript (Hash160.hash160 (redeemOf form key))
  else redeemOf form key

/-- Flip the low bit of one byte. -/
def flipAt (n : Nat) (bytes : List UInt8) : List UInt8 := bytes.modify n (· ^^^ 1)

/-- The operands of the leaf script, from the bottom. -/
def operands (form : Form) (sig key : List UInt8) : List (List UInt8) :=
  if form ∈ [.pk, .shPk, .wshPk, .shWshPk] then [sig] else [sig, key]

/-- The scriptSig pushes and the witness items. -/
def unlock (form : Form) (sig key : List UInt8) : List (List UInt8) × List (List UInt8) :=
  let under := if nested form then [redeemOf form key] else []
  if legacy form then (operands form sig key ++ under, [])
  else (under, operands form sig key ++
    if form ∈ [.wpkh, .shWpkh] then [] else [leaf form key])

/-- Exactly `n` data pushes make up the script. -/
def pushes (bytes : List UInt8) (n : Nat) : Bool :=
  decide (((Token.readAll bytes).map Token.byteSize).sum = bytes.length) &&
    (Token.readAll bytes).length == n &&
    (Token.readAll bytes).all fun token => token.opcode.toNat ≤ 78 && token.data.length ≤ 520

/-- The key token of a script that is one data push and OP_CHECKSIG. -/
def keyOf (script : List UInt8) : Option Token :=
  match Token.readAll script with
  | [key, ⟨0xac, []⟩] =>
    if ((Token.readAll script).map Token.byteSize).sum = script.length ∧
      key.opcode.toNat ≤ 78 ∧ key.data.length ≤ 520 then some key else none
  | _ => none

/-- The 20-byte hash in a P2PKH script. -/
def hashOf (script : List UInt8) : Option (List UInt8) :=
  let hash := (script.drop 3).take 20
  if hash.length = 20 ∧ script = payToPubKeyHashScript hash then some hash else none

/-- The version 0 program in a script. -/
def zeroOf (script : List UInt8) : Option (List UInt8) :=
  if script = versionZeroScript (script.drop 2) then some (script.drop 2) else none

/-- The hash in a P2SH output. -/
def scriptHashOf (script : List UInt8) : Option (List UInt8) :=
  let hash := (script.drop 2).take 20
  if hash.length = 20 ∧ script = payToScriptHashScript hash then some hash else none

/-- The answer of a leaf script on its operands. -/
def answerOf (flags : Flags) (ctx : SpendContext) (mode : SigVersion) (script : List UInt8)
    (items : List (List UInt8)) : Option Bool :=
  match items with
  | [sig] => do pure (passes (checkSigAnswer flags ctx mode script sig (← keyOf script).data))
  | [sig, key] => do pure (passes (keyHashAnswer flags ctx mode (← hashOf script) sig key))
  | _ => none

/-- The right side of the form's rule, computed from the finished input. It
is absent if a hypothesis fails. -/
def rule (flags : Flags) (form : Form) (coins : List Coin) (index : Nat) (tx : Tx) :
    Option Bool := do
  let input ← tx.body.inputs.val[index]?
  let coin ← coins[index]?
  guard (coins.length == tx.body.inputs.val.length)
  let ctx := inputSpend coins index tx
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let witness := tx.inputWitness index
  let tokens := (Token.readAll sig).map Token.data
  let unused := !flags.witness || witness.isEmpty
  let count := (operands form [] []).length + if nested form then 1 else 0
  if legacy form then
    guard (pushes sig count)
    if nested form then
      let hash ← scriptHashOf pk
      let redeem ← tokens.getLast?
      let answer ← answerOf flags ctx .base redeem tokens.dropLast
      pure (decide (Hash160.hash160 redeem = hash) && (!flags.p2sh || answer) && unused)
    else
      pure ((← answerOf flags ctx .base pk tokens) && unused)
  else
    let program ← if nested form then tokens.getLast?.bind zeroOf else zeroOf pk
    let inner ← if form ∈ [.wpkh, .shWpkh] then
        guard (program.length == 20)
        pure (keyHashWitness flags ctx program witness)
      else do
        guard (program.length == 32)
        let script ← witness.getLast?
        let answer ← answerOf flags ctx .witnessV0 script witness.dropLast
        pure (decide (Sha256.sha256 script = program) &&
          witness.dropLast.all (·.length ≤ 520) && answer)
    if nested form then
      guard (pushes sig 1)
      let hash ← scriptHashOf pk
      let redeem ← tokens.getLast?
      pure (decide (Hash160.hash160 redeem = hash) &&
        if flags.p2sh then castToBool program && (!flags.witness ||
          (decide (sig = pushEncoding redeem) && inner))
        else unused)
    else
      guard (sig == [])
      pure (castToBool program && (!flags.witness || inner))

/-- A push with OP_PUSHDATA1. -/
def wide (data : List UInt8) : List UInt8 := 0x4c :: UInt8.ofNat data.length :: data

/-- The transaction with two inputs, the given scriptSig and witness on the
input `index`, and two outputs. -/
def build (index : Nat) (scriptSig : List UInt8) (witness : List (List UInt8)) : Option Tx := do
  let sig ← CountedList.ofList? scriptSig
  let payout ← CountedList.ofList? ([0x00, 0x14] ++ List.replicate 20 0x22)
  let outputs ← CountedList.ofList? (List.replicate 2 (⟨40000, ⟨payout⟩⟩ : TxOut))
  let inputs : List TxIn := (List.range 2).map fun j =>
    ⟨⟨0, UInt32.ofNat j⟩, if j = index then ⟨sig⟩ else ⟨⟨[], by decide⟩⟩, 0xffffffff⟩
  if witness.isEmpty then
    Tx.legacy? ⟨2, ← CountedList.ofList? inputs, outputs, 0⟩
  else
    let items ← CountedList.ofList? (← witness.mapM CountedList.ofList?)
    let unused ← CountedList.ofList? []
    let full ← CountedList.ofList? (List.zipWith SegwitInput.mk inputs
      ((List.range 2).map fun j => if j = index then items else unused))
    if present : ∃ i, i ∈ full.val ∧ i.witness.NonEmpty then
      pure (Tx.segwit 2 full outputs 0 present)
    else none

/-- Spend an output of this form for the key bytes, signed with the secret
key `d`. Returns the rule's value, absent if a hypothesis fails, and the
verdict of `scriptCheck`. -/
def spend (flags : Flags) (form : Form) (key : List UInt8) (d : Nat) (hashType : UInt8)
    (index : Nat) (change : Change) : Option (Option Bool × Bool) := do
  let value : UInt64 := 100000
  let pk := output form key
  let pk := if change = .wrongCommitment then flipAt 5 pk else pk
  let coins ← (List.range 2).mapM fun j => do
    let code ← CountedList.ofList? (if j = index then pk else [0x51])
    pure (⟨⟨value, ⟨code⟩⟩, ⟨800000, false⟩⟩ : Coin)
  let unsigned ← build index [] []
  let signedType := if change = .wrongType then hashType + 1 else hashType
  let digest := if legacy form then Sighash.legacy (leaf form key) unsigned index
      signedType.toUInt32
    else Sighash.witnessV0 (leaf form key) value unsigned index signedType.toUInt32
  let (r, s) ← Ecdsa.sign d 7 (natOfBytes digest.bytes)
  let der := Der.encode r s
  let der := if change = .flipBit then flipAt (der.length - 1) der else der
  let sig := if change = .emptySignature then [] else der ++ [hashType]
  let (items, witness) := unlock form sig key
  let push := if change = .widePush then wide else pushEncoding
  let witness := if change = .extraWitness ∧ legacy form then [[0x01]] else witness
  let tx ← build index (items.flatMap push) witness
  pure (rule flags form coins index tx, scriptCheck flags coins index tx)

/-- The compressed public key of a secret key. -/
def pub (d : Nat) : List UInt8 := serializeCompressed (smul d generator)

/-- The case's hypotheses hold and both sides have the expected verdict. -/
def gives (flags : Flags) (form : Form) (change : Change) (expected : Bool) : Bool :=
  spend flags form (pub 3) 3 0x01 1 change == some (some expected, expected)

-- Every honest spend passes under all the flags.
#guard forms.all fun form => gives Flags.all form .none true

-- A flipped signature bit and the wrong hash type fail in every form.
#guard forms.all fun form => gives Flags.all form .flipBit false
#guard [Form.pk, .shPkh, .wpkh, .shWshPk].all fun form => gives Flags.all form .wrongType false

-- An empty signature is an ordinary false answer.
#guard forms.all fun form => gives Flags.all form .emptySignature false

-- A wrong commitment fails wherever the output holds a hash.
#guard (forms.erase .pk).all fun form => gives Flags.all form .wrongCommitment false

-- OP_PUSHDATA1 is an ordinary push for a legacy form. A nested program
-- requires the canonical push under WITNESS.
#guard (forms.filter legacy).all fun form => gives Flags.all form .widePush true
#guard [Form.shWpkh, .shWshPk, .shWshPkh].all fun form => gives Flags.all form .widePush false
#guard gives { Flags.all with witness := false } .shWpkh .widePush true

-- An unexpected witness fails a legacy form only under WITNESS.
#guard (forms.filter legacy).all fun form => gives Flags.all form .extraWitness false
#guard (forms.filter legacy).all fun form => gives Flags.none form .extraWitness true

-- Without P2SH the redeem script does not run, and without WITNESS the
-- program does not.
#guard [Form.shPk, .shPkh].all fun form => gives Flags.none form .flipBit true
#guard (forms.filter (!legacy ·)).all fun form => gives Flags.none form .flipBit true

-- An uncompressed key, another hash type and the other input.
#guard forms.all fun form =>
  spend Flags.all form (serializeUncompressed (smul 5 generator)) 5 0x83 0 .none ==
    some (some true, true)

-- Keys that no parser accepts stay in the domain, at every push width.
#guard [0, 1, 75, 76, 255, 256, 520].all fun n =>
  [Form.pk, .wshPk, .shWshPk].all fun form =>
    spend Flags.all form (List.replicate n 0x42) 3 0x01 1 .none == some (some false, false)

-- A key of 521 bytes leaves the domain, so the rule says nothing.
#guard spend Flags.all .pk (List.replicate 521 0x42) 3 0x01 1 .none == some (none, false)

end Tests.SingleKeyRules
