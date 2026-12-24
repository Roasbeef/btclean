import BtcLean.Impl.ISA.Spend.LegacyRules

/-!
  # P2WPKH and single-key P2WSH, native and nested

  A version 0 program can sit in the output or in a P2SH redeem script.
  Both forms run the same program check. These theorems reduce the selected
  input to that check and then to one witness v0 signature answer.

  Without the witness rule a native output needs only a true program, and a
  nested output runs only its redeem script. The all-zero programs are false,
  so they stay in the statements.

  Checked claims:
  * Native P2WPKH passes exactly for a two-item witness within the element
    limit whose key-hash answer is true.
  * P2WSH does the same for a P2PK or P2PKH witness script with the
    committed SHA-256. The signature commits to the witness script.
  * The nested forms add the redeem script's hash and require its canonical
    push as the whole unlocking script.
  * A native spend with a nonempty unlocking script fails.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {redeem key : Token} {flags : Flags} {ctx : SpendContext} {wrapped : Bool}
  {program hash inner script signature pubkey : List UInt8}
  {items witness : List (List UInt8)} {answer : Except ScriptError Bool}

/-! ## The program script -/

/-- The script of a version 0 witness program: OP_0 and a push of the
program. -/
def versionZeroScript (program : List UInt8) : List UInt8 := 0x00 :: pushEncoding program

/-- A version 0 program of 2 to 40 bytes is recognized with its bytes. -/
theorem witnessProgram_versionZero (low : 2 ≤ program.length) (high : program.length ≤ 40) :
    witnessProgram? (versionZeroScript program) = some (0, program) := by
  have mod : program.length % 256 = program.length := by omega
  simp [witnessProgram?, versionZeroScript, pushEncoding_of_length_le (show program.length ≤ 75
    by omega), mod]
  omega

/-- Running the program script leaves the program on top of an empty item. -/
theorem eval_versionZero (flags : Flags) (checker : SignatureChecker)
    (size : program.length ≤ 75) :
    eval flags .base checker 0 (versionZeroScript program) [] = .ok [program, []] := by
  have same : versionZeroScript program = [[], program].flatMap pushEncoding := by
    simp [versionZeroScript, pushEncoding]
  rw [same, eval_pushes [[], program] [] (by simp; omega) (by simp) (by simp)]
  rfl

/-! ## Native and nested places -/

/-- A native version 0 output with an empty unlocking script passes exactly
if the program is a true stack item and the program check accepts the
witness, when the witness rule is active. -/
theorem scriptCheck_nativeProgram (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (low : 2 ≤ program.length) (high : program.length ≤ 40) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness || spendVerdict (verifyWitnessProgram flags
        (inputSpend coins i tx) (tx.inputWitness i) 0 program false))) := by
  rw [scriptCheck_eq flags ordered selected spent, unlock, pk,
    verifyScript_nativeProgram (witnessProgram_versionZero low high)
      (eval_versionZero flags _ (by omega))]
  cases castToBool program <;> cases flags.witness <;> rfl

/-- With the witness rule active, a native version 0 output rejects every
nonempty unlocking script. -/
theorem scriptCheck_nativeMalleated (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val ≠ [])
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (low : 2 ≤ program.length) (high : program.length ≤ 40) (on : flags.witness = true) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, pk]
  exact verifyScript_nativeMalleated (witnessProgram_versionZero low high) on unlock

/-- One data push of a version 0 program script spends a P2SH output exactly
if the hash matches and the active rules accept. P2SH needs a true program.
The witness rule needs the canonical push and an accepting program check.
Without P2SH only an unexpected witness can still fail. -/
theorem scriptCheck_nestedProgram (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : redeem.data = versionZeroScript program)
    (low : 2 ≤ program.length) (high : program.length ≤ 40) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) &&
        if flags.p2sh then
          castToBool program && (!flags.witness ||
            (decide (input.scriptSig.code.val = pushEncoding redeem.data) &&
              spendVerdict (verifyWitnessProgram flags (inputSpend coins i tx)
                (tx.inputWitness i) 0 program true)))
        else !flags.witness || (tx.inputWitness i).isEmpty) := by
  have first := unlock.eval flags ((inputSpend coins i tx).signatureChecker none none) (by simp)
  simp only [List.map_cons, List.map_nil, List.reverse_singleton] at first
  have run := eval_versionZero flags ((inputSpend coins i tx).signatureChecker none none)
    (program := program) (by omega)
  have shape := witnessProgram_versionZero low high
  rw [← lock] at run shape
  rw [scriptCheck_eq flags ordered selected spent, pk,
    verifyScript_nestedProgram shape first unlock.pushOnly (by simp) run size]
  by_cases same : Hash160.hash160 redeem.data = hash
  swap
  · rw [ite_eq_right same, decide_eq_false same]
    rfl
  rw [ite_eq_left same, decide_eq_true same]
  cases flags.p2sh
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_and, spendVerdict_unused]
  cases castToBool program
  · rfl
  cases flags.witness
  · rfl
  by_cases canonical : input.scriptSig.code.val = pushEncoding redeem.data
  · simp [canonical]
  simp [canonical, spendVerdict]

/-! ## Program verdicts -/

/-- The 20-byte program accepts exactly a signature and a key, each within
520 bytes, whose key-hash answer is true. -/
def keyHashWitness (flags : Flags) (ctx : SpendContext) (program : List UInt8)
    (witness : List (List UInt8)) : Bool :=
  match witness with
  | [signature, pubkey] => decide (signature.length ≤ 520) && decide (pubkey.length ≤ 520) &&
      passes (keyHashAnswer flags ctx .witnessV0 program signature pubkey)
  | _ => false

/-- For every witness, the 20-byte program's check is the key-hash witness
rule, native or nested. -/
theorem verdict_keyHashProgram (size : program.length = 20) :
    spendVerdict (verifyWitnessProgram flags ctx witness 0 program wrapped) =
      keyHashWitness flags ctx program witness := by
  by_cases two : witness.length = 2
  · obtain ⟨signature, pubkey, rfl⟩ := List.length_eq_two.mp two
    rw [verifyWitnessProgram_keyHashAnswer size]
    unfold keyHashWitness
    split_ifs with long
    · rcases long with long | long <;> simp [spendVerdict, long]
    rw [not_or, not_lt, not_lt] at long
    simp [spendVerdict_answer, long]
  rw [verifyWitnessProgram_keyHashCount size two]
  match witness with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [_, _] => exact absurd rfl two

/-- A 32-byte program accepts a witness script with a known answer exactly if
the script has the committed SHA-256, every operand is within 520 bytes and
the answer is true. The witness lists the operands from the bottom. -/
theorem verdict_scriptProgram (ask : Answers flags ctx .witnessV0 script items answer)
    (size : program.length = 32) :
    spendVerdict (verifyWitnessProgram flags ctx (items.reverse ++ [script]) 0 program wrapped) =
      (decide (Sha256.sha256 script = program) && items.all (·.length ≤ 520) &&
        passes answer) := by
  rw [verifyWitnessProgram_scriptAnswer ask size]
  by_cases same : Sha256.sha256 script = program
  swap
  · rw [ite_eq_right same, decide_eq_false same]
    rfl
  rw [ite_eq_left same, decide_eq_true same]
  have limits : items.all (·.length ≤ 520) = !items.any (520 < ·.length) :=
    Bool.eq_iff_iff.mpr (by simp)
  rw [limits]
  cases items.any (520 < ·.length)
  · simp [spendVerdict_answer]
  rfl

/-- The verdict of a 32-byte program for the witness script
`<key> OP_CHECKSIG` and one signature. -/
theorem verdict_pubKeyProgram (lock : KeyScript script key) (size : program.length = 32) :
    spendVerdict (verifyWitnessProgram flags ctx [signature, script] 0 program wrapped) =
      (decide (Sha256.sha256 script = program) && decide (signature.length ≤ 520) &&
        passes (checkSigAnswer flags ctx .witnessV0 script signature key.data)) := by
  simpa using verdict_scriptProgram (wrapped := wrapped)
    (lock.answers (flags := flags) (ctx := ctx) (signature := signature) (by decide)) size

/-- The verdict of a 32-byte program for the P2PKH witness script, a
signature and a key. -/
theorem verdict_keyHashScriptProgram (width : inner.length = 20) (size : program.length = 32) :
    spendVerdict (verifyWitnessProgram flags ctx
      [signature, pubkey, payToPubKeyHashScript inner] 0 program wrapped) =
      (decide (Sha256.sha256 (payToPubKeyHashScript inner) = program) &&
        (decide (pubkey.length ≤ 520) && decide (signature.length ≤ 520)) &&
        passes (keyHashAnswer flags ctx .witnessV0 inner signature pubkey)) := by
  simpa using verdict_scriptProgram (wrapped := wrapped)
    (keyHash_answers (flags := flags) (ctx := ctx) (version := .witnessV0)
      (signature := signature) (pubkey := pubkey) width (by decide)) size

/-! ## P2WPKH -/

/-- Native P2WPKH with an empty unlocking script passes exactly if the
program is a true stack item and, under the witness rule, the witness is a
signature and a key whose key-hash answer is true. -/
theorem scriptCheck_witnessKeyHash (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 20) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness ||
        keyHashWitness flags (inputSpend coins i tx) program (tx.inputWitness i))) := by
  rw [scriptCheck_nativeProgram flags ordered selected spent unlock pk (by omega) (by omega),
    verdict_keyHashProgram size]

/-- P2SH-wrapped P2WPKH with both rules active passes exactly if the redeem
script has the committed hash, its canonical push is the whole unlocking
script, the program is a true stack item and the witness is a signature and a
key whose key-hash answer is true. -/
theorem scriptCheck_nestedKeyHash (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (width : hash.length = 20) (lock : redeem.data = versionZeroScript program)
    (size : program.length = 20) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) && (castToBool program &&
        (decide (input.scriptSig.code.val = pushEncoding redeem.data) &&
          keyHashWitness flags (inputSpend coins i tx) program (tx.inputWitness i)))) := by
  rw [scriptCheck_nestedProgram flags ordered selected spent unlock pk width lock (by omega)
    (by omega), verdict_keyHashProgram size, p2sh, on]
  rfl

/-! ## P2WSH with one key -/

/-- Native P2WSH with the witness `signature script`, for the script
`<key> OP_CHECKSIG`, passes exactly if the program is a true stack item and,
under the witness rule, the script has the committed SHA-256, the signature
has at most 520 bytes and its answer is true. -/
theorem scriptCheck_witnessPubKey (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness || (decide (Sha256.sha256 script = program) &&
        decide (signature.length ≤ 520) &&
        passes (checkSigAnswer flags (inputSpend coins i tx) .witnessV0 script signature
          key.data)))) := by
  rw [scriptCheck_nativeProgram flags ordered selected spent unlock pk (by omega) (by omega),
    supplied, verdict_pubKeyProgram lock size]

/-- Native P2WSH with the witness `signature pubkey script`, for the P2PKH
script of a 20-byte hash, passes exactly if the program is a true stack item
and, under the witness rule, the script has the committed SHA-256, both
operands have at most 520 bytes and the key-hash answer is true. -/
theorem scriptCheck_witnessScriptKeyHash (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner]) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness ||
        (decide (Sha256.sha256 (payToPubKeyHashScript inner) = program) &&
          (decide (pubkey.length ≤ 520) && decide (signature.length ≤ 520)) &&
          passes (keyHashAnswer flags (inputSpend coins i tx) .witnessV0 inner signature
            pubkey)))) := by
  rw [scriptCheck_nativeProgram flags ordered selected spent unlock pk (by omega) (by omega),
    supplied, verdict_keyHashScriptProgram width size]

/-- P2SH-wrapped P2WSH with a P2PK witness script adds the redeem script's
hash and its canonical push to the native conditions, with both rules
active. -/
theorem scriptCheck_nestedPubKey (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (width : hash.length = 20) (outer : redeem.data = versionZeroScript program)
    (size : program.length = 32) (supplied : tx.inputWitness i = [signature, script])
    (lock : KeyScript script key) (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) && (castToBool program &&
        (decide (input.scriptSig.code.val = pushEncoding redeem.data) &&
          (decide (Sha256.sha256 script = program) && decide (signature.length ≤ 520) &&
            passes (checkSigAnswer flags (inputSpend coins i tx) .witnessV0 script signature
              key.data))))) := by
  rw [scriptCheck_nestedProgram flags ordered selected spent unlock pk width outer (by omega)
    (by omega), supplied, verdict_pubKeyProgram lock size, p2sh, on]
  rfl

/-- P2SH-wrapped P2WSH with a P2PKH witness script adds the redeem script's
hash and its canonical push to the native conditions, with both rules
active. -/
theorem scriptCheck_nestedScriptKeyHash (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (outerWidth : hash.length = 20) (outer : redeem.data = versionZeroScript program)
    (size : program.length = 32) (width : inner.length = 20)
    (supplied : tx.inputWitness i = [signature, pubkey, payToPubKeyHashScript inner])
    (p2sh : flags.p2sh = true) (on : flags.witness = true) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) && (castToBool program &&
        (decide (input.scriptSig.code.val = pushEncoding redeem.data) &&
          (decide (Sha256.sha256 (payToPubKeyHashScript inner) = program) &&
            (decide (pubkey.length ≤ 520) && decide (signature.length ≤ 520)) &&
            passes (keyHashAnswer flags (inputSpend coins i tx) .witnessV0 inner signature
              pubkey))))) := by
  rw [scriptCheck_nestedProgram flags ordered selected spent unlock pk outerWidth outer (by omega)
    (by omega), supplied, verdict_keyHashScriptProgram width size, p2sh, on]
  rfl

end BtcLean.Impl.ISA.Spend
