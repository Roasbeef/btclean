import BtcLean.Impl.ISA.Spend.MultisigRules
import Tests.SingleKeyRules

/-!
  # Multisig spend rules on concrete transactions

  Each case builds and signs a two-input transaction that spends an m-of-n
  script in one of four forms: bare, P2SH, P2WSH and P2WSH inside P2SH. The
  matching rule in `BtcLean.Impl.ISA.Spend` reduces `scriptCheck` to one
  multisig answer.

  As in `Tests.SingleKeyRules`, a case returns the right side of the rule,
  absent if a hypothesis fails on the finished transaction, and the verdict
  of `scriptCheck`.

  Checked claims:
  * Honest spends pass in all four forms, with 1 to 20 keys and with counts
    spelled as opcodes or as data pushes.
  * A damaged, reordered or repeated signature fails in every form that runs
    the script.
  * The extra item must be empty only under NULLDUMMY.
  * A signature that also appears as a key push is removed from the script
    code in the bare and P2SH forms.
  * No required signatures, wide pushes and keys no parser accepts stay in
    the domain.
-/

namespace Tests.MultisigRules

open BtcLean BtcLean.Script BtcLean.Script.Interpreter BtcLean.Secp256k1 BtcLean.Serialize
  BtcLean.Impl.ISA.Spend
open Tests.SingleKeyRules (build flipAt pub pushes scriptHashOf wide zeroOf)

set_option linter.hashCommand false

/-- The place of the m-of-n script. -/
inductive Form where
  /-- The output script. -/
  | bare
  /-- A P2SH redeem script. -/
  | sh
  /-- A native P2WSH witness script. -/
  | wsh
  /-- A P2WSH witness script inside P2SH. -/
  | shWsh
  deriving DecidableEq

/-- One change to an honest spend. -/
inductive Change where
  /-- The honest spend. -/
  | none
  /-- The first signature has the low bit of its last DER byte flipped. -/
  | flipBit
  /-- The first signature is a single byte, which DERSIG rejects. -/
  | badDer
  /-- The signatures are in reverse order. -/
  | reverseOrder
  /-- The first signature is supplied for every signer. -/
  | repeated
  /-- The extra item is one nonzero byte. -/
  | fullExtra
  /-- The extra item has 521 bytes. -/
  | longExtra
  /-- The signatures commit to another amount. -/
  | wrongAmount
  /-- The hash in the output has its first bit flipped. -/
  | wrongCommitment
  /-- The scriptSig pushes use OP_PUSHDATA1. -/
  | widePush
  /-- A legacy form carries a one-item witness. -/
  | extraWitness
  deriving DecidableEq

/-- One spend. The signers are positions in `secrets`. -/
structure Case where
  /-- The place of the script. -/
  form : Form
  /-- The change to the honest spend. -/
  change : Change := .none
  /-- The active rules. -/
  flags : Flags := Flags.all
  /-- The secret keys of the last public keys in the script. -/
  secrets : List Nat := [3, 5, 9]
  /-- The positions of the signing keys. -/
  signers : List Nat := [0, 2]
  /-- Key items placed before the public keys. -/
  others : List (List UInt8) := []
  /-- Spell both counts as data pushes. -/
  pushedCounts : Bool := false
  /-- Add the first signature as the first key. -/
  embed : Bool := false
  /-- The hash type of every signature. -/
  hashType : UInt8 := 0x01
  /-- The spending input. -/
  index : Nat := 0

/-- Every form. -/
def forms : List Form := [.bare, .sh, .wsh, .shWsh]

/-- A count as a small-integer opcode, or as a pushed number. -/
def countBytes (pushed : Bool) (n : Nat) : List UInt8 :=
  if pushed ∨ n = 0 ∨ 16 < n then pushEncoding (ScriptNum.encode n) else [UInt8.ofNat (0x50 + n)]

/-- The m-of-n script. `total` can exceed the number of listed keys. -/
def lockBytes (pushed : Bool) (m total : Nat) (keys : List (List UInt8)) : List UInt8 :=
  countBytes pushed m ++ keys.flatMap pushEncoding ++ countBytes pushed total ++ [0xae]

/-- `CountToken`, decided. -/
def isCount (token : Token) (n : Nat) : Bool :=
  (token.data == [] && token.opcode.toNat == 0x50 + n && decide (1 ≤ n) && decide (n ≤ 16)) ||
    (decide (token.opcode.toNat ≤ 78) &&
      match readNumber token.data with
      | .ok value => value == n
      | .error _ => false)

/-- The key tokens of a script that satisfies `MultisigScript` for `m`
signatures. -/
def keysOf (script : List UInt8) (m : Nat) : Option (List Token) := do
  let tokens := Token.readAll script
  let required ← tokens.head?
  let total ← tokens.dropLast.getLast?
  let keys := tokens.tail.dropLast.dropLast
  guard ((tokens.map Token.byteSize).sum == script.length && script.length ≤ 10000)
  guard (tokens == required :: (keys ++ [total, ⟨0xae, []⟩]))
  guard (isCount required m && isCount total keys.length)
  guard (keys.all fun key => key.opcode.toNat ≤ 78 && key.data.length ≤ 520)
  guard (m ≤ keys.length && keys.length ≤ 20)
  pure keys

/-- The verdict of the multisig answer for the extra item and the signatures,
listed from the bottom. -/
def answerOf (flags : Flags) (ctx : SpendContext) (mode : SigVersion) (script : List UInt8)
    (items : List (List UInt8)) : Option Bool := do
  let extra ← items.head?
  let keys ← keysOf script items.tail.length
  pure (passes (multisigAnswer flags ctx mode script extra items.tail (keys.map Token.data)))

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
  let inner (program : List UInt8) : Option Bool := do
    guard (program.length == 32)
    let script ← witness.getLast?
    let answer ← answerOf flags ctx .witnessV0 script witness.dropLast
    pure (decide (Sha256.sha256 script = program) &&
      witness.dropLast.all (·.length ≤ 520) && answer)
  match form with
  | .bare =>
    guard (pushes sig tokens.length && sig.length ≤ 10000)
    pure ((← answerOf flags ctx .base pk tokens) && unused)
  | .sh =>
    guard (pushes sig tokens.length && sig.length ≤ 10000)
    let hash ← scriptHashOf pk
    let redeem ← tokens.getLast?
    let answer ← answerOf flags ctx .base redeem tokens.dropLast
    pure (decide (Hash160.hash160 redeem = hash) && (!flags.p2sh || answer) && unused)
  | .wsh =>
    guard (sig == [])
    let program ← zeroOf pk
    pure (castToBool program && (!flags.witness || (← inner program)))
  | .shWsh =>
    guard (pushes sig 1 && flags.p2sh && flags.witness)
    let hash ← scriptHashOf pk
    let redeem ← tokens.getLast?
    let program ← zeroOf redeem
    pure (decide (Hash160.hash160 redeem = hash) && (castToBool program &&
      (decide (sig = pushEncoding redeem) && (← inner program))))

/-- Build and sign the case. Returns the rule's value, absent if a hypothesis
fails, and the verdict of `scriptCheck`. -/
def spend (c : Case) : Option (Option Bool × Bool) := do
  let base := c.form = .bare ∨ c.form = .sh
  let value : UInt64 := 100000
  let keys := c.others ++ c.secrets.map pub
  let m := c.signers.length
  let total := keys.length + if c.embed then 1 else 0
  let signed := lockBytes c.pushedCounts m total keys
  let unsigned ← build c.index [] []
  let amount := if c.change = .wrongAmount then value + 1 else value
  let digest := if base then Sighash.legacy signed unsigned c.index c.hashType.toUInt32
    else Sighash.witnessV0 signed amount unsigned c.index c.hashType.toUInt32
  let sigs ← c.signers.mapM fun j => do
    let (r, s) ← Ecdsa.sign (← c.secrets[j]?) (7 + j) (natOfBytes digest.bytes)
    pure (Der.encode r s ++ [c.hashType])
  let first := sigs.headD []
  let script := lockBytes c.pushedCounts m total (if c.embed then first :: keys else keys)
  let sigs := match c.change with
    | .flipBit => flipAt (first.length - 2) first :: sigs.tail
    | .badDer => [0x30] :: sigs.tail
    | .reverseOrder => sigs.reverse
    | .repeated => sigs.map fun _ => first
    | _ => sigs
  let extra : List UInt8 := match c.change with
    | .fullExtra => [0x01]
    | .longExtra => List.replicate 521 0x00
    | _ => []
  let program := versionZeroScript (Sha256.sha256 script)
  let pk := match c.form with
    | .bare => script
    | .sh => payToScriptHashScript (Hash160.hash160 script)
    | .wsh => program
    | .shWsh => payToScriptHashScript (Hash160.hash160 program)
  let pk := if c.change = .wrongCommitment then flipAt 5 pk else pk
  let (items, witness) : List (List UInt8) × List (List UInt8) := match c.form with
    | .bare => (extra :: sigs, [])
    | .sh => (extra :: sigs ++ [script], [])
    | .wsh => ([], extra :: sigs ++ [script])
    | .shWsh => ([program], extra :: sigs ++ [script])
  let push := if c.change = .widePush then wide else pushEncoding
  let witness := if c.change = .extraWitness ∧ base then [[0x01]] else witness
  let coins ← (List.range 2).mapM fun j => do
    let code ← CountedList.ofList? (if j = c.index then pk else [0x51])
    pure (⟨⟨value, ⟨code⟩⟩, ⟨800000, false⟩⟩ : Coin)
  let tx ← build c.index (items.flatMap push) witness
  pure (rule c.flags c.form coins c.index tx, scriptCheck c.flags coins c.index tx)

/-- The case's hypotheses hold and both sides have the expected verdict. -/
def gives (c : Case) (expected : Bool) : Bool := spend c == some (some expected, expected)

-- Honest 2-of-3 spends pass in every form, on both inputs, with counts
-- spelled either way.
#guard forms.all fun form => gives { form } true
#guard forms.all fun form => gives { form, index := 1, pushedCounts := true, hashType := 0x83 } true

-- One of one, all of three, and the last key alone.
#guard forms.all fun form => gives { form, secrets := [3], signers := [0] } true
#guard forms.all fun form => gives { form, signers := [0, 1, 2] } true
#guard forms.all fun form => gives { form, signers := [2] } true

-- No required signature needs only the extra item.
#guard forms.all fun form => gives { form, signers := [] } true
#guard forms.all fun form => gives { form, signers := [], change := .fullExtra } false

-- A damaged, badly encoded, reordered or repeated signature fails.
#guard [Change.flipBit, .badDer, .reverseOrder, .repeated].all fun change =>
  forms.all fun form => gives { form, change } false

-- Only witness v0 commits to the amount.
#guard forms.all fun form =>
  gives { form, change := .wrongAmount } (form == .bare || form == .sh)

-- A wrong commitment fails wherever the output holds a hash.
#guard [Form.sh, .wsh, .shWsh].all fun form => gives { form, change := .wrongCommitment } false

-- NULLDUMMY requires an empty extra item.
#guard forms.all fun form => gives { form, change := .fullExtra } false
#guard forms.all fun form =>
  gives { form, change := .fullExtra, flags := { Flags.all with nullDummy := false } } true

-- P2WSH limits every operand to 520 bytes, even without NULLDUMMY. A longer
-- push leaves the domain of the legacy rules.
#guard [Form.wsh, .shWsh].all fun form =>
  gives { form, change := .longExtra, flags := { Flags.all with nullDummy := false } } false
#guard spend { form := .bare, change := .longExtra } == some (none, false)

-- OP_PUSHDATA1 is an ordinary push for a legacy form. A nested program
-- requires the canonical push.
#guard gives { form := .bare, change := .widePush } true
#guard gives { form := .sh, change := .widePush } true
#guard gives { form := .shWsh, change := .widePush } false

-- An unexpected witness fails a legacy form only under WITNESS.
#guard [Form.bare, .sh].all fun form => gives { form, change := .extraWitness } false
#guard [Form.bare, .sh].all fun form =>
  gives { form, change := .extraWitness, flags := Flags.none } true

-- Without P2SH the redeem script does not run, and without WITNESS the
-- witness script does not. The bare script always runs.
#guard gives { form := .sh, change := .flipBit, flags := Flags.none } true
#guard gives { form := .wsh, change := .flipBit, flags := Flags.none } true
#guard gives { form := .bare, change := .flipBit, flags := Flags.none } false

-- A signature that is also a key push is removed from the script code before
-- hashing, except in witness v0.
#guard forms.all fun form =>
  gives { form, signers := [1], embed := true } (form == .bare || form == .sh)

-- Keys that no parser accepts stay in the domain at every push width.
#guard [0, 1, 75, 76, 255, 256, 520].all fun n => [Form.bare, .wsh].all fun form =>
  gives { form, others := [List.replicate n 0x42] } true
#guard spend { form := .bare, others := [List.replicate 521 0x42] } == some (none, false)

-- Up to 20 keys are allowed, with 20 signatures. A P2SH redeem script fits
-- 15 compressed keys.
#guard [Form.bare, .wsh].all fun form =>
  gives { form, secrets := (List.range 20).map (· + 2), signers := List.range 20 } true
#guard gives { form := .sh, secrets := (List.range 15).map (· + 2), signers := List.range 15 } true
#guard spend { form := .bare, others := List.replicate 18 [] } == some (none, false)

end Tests.MultisigRules
