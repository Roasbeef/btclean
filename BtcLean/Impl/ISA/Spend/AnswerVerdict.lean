import BtcLean.Impl.ISA.Spend.ScriptAnswer

/-!
  # From a script's answer to the spend verdict

  A single-signature script appears in one of four places. Each place adds
  its own checks around the answer. This module proves those checks once,
  for any script with a known answer, and keeps the exact error. The
  template modules only supply the script and its operands.

  Checked claims:
  * A bare output succeeds on a true answer, then an enabled witness rule
    rejects a nonempty witness.
  * A P2SH output compares the redeem script's hash first, then takes the
    redeem script's answer if P2SH is active.
  * A version 0 script program checks the script's SHA-256, the size of
    each witness item, the answer and the clean stack, in that order.
  * A native or nested witness program depends only on its own check, once
    the legacy pass has left a true top.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {flags : Flags} {ctx : SpendContext} {sig lock redeem hash program : List UInt8}
  {items rest witness : List (List UInt8)} {answer : Except ScriptError Bool} {version : Nat}
  {top : List UInt8} {wrapped : Bool}

/-! ## Verdicts -/

/-- A script that ends with this answer on top passes on true. False is
EVAL_FALSE, and an error stops the script. -/
def answerVerdict (answer : Except ScriptError Bool) : Except SpendError Unit :=
  match answer with
  | .error error => .error (.script error)
  | .ok true => .ok ()
  | .ok false => .error .evalFalse

/-- An input that spends no witness program must have an empty witness once
the witness rule is active. -/
def witnessUnused (flags : Flags) (witness : List (List UInt8)) : Except SpendError Unit :=
  if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok ()

/-- Whether the answer is true. -/
def passes (answer : Except ScriptError Bool) : Bool :=
  match answer with
  | .error _ => false
  | .ok ok => ok

/-- The answer's verdict accepts exactly a true answer. -/
theorem spendVerdict_answer : spendVerdict (answerVerdict answer) = passes answer := by
  rcases answer with _ | _ | _ <;> rfl

/-- The witness rule accepts if it is inactive or the witness is empty. -/
theorem spendVerdict_unused :
    spendVerdict (witnessUnused flags witness) = (!flags.witness || witness.isEmpty) := by
  unfold witnessUnused
  cases flags.witness <;> cases witness <;> rfl

/-- Two checks in sequence accept exactly if both do. -/
theorem spendVerdict_bind {first next : Except SpendError Unit} :
    spendVerdict (first.bind fun _ => next) = (spendVerdict first && spendVerdict next) := by
  cases first <;> rfl

/-- The signature answer is true exactly if the encoding rule admits the
signature and the ECDSA check for its script code succeeds. -/
theorem passes_checkSigAnswer {mode : SigVersion} {code signature key : List UInt8} :
    passes (checkSigAnswer flags ctx mode code signature key) =
      ((!flags.derSig || signature.isEmpty || isValidSignatureEncoding signature) &&
        ctx.checkEcdsa signature key (ecdsaScriptCode mode code signature) mode) := by
  unfold checkSigAnswer checkSignatureEncoding
  cases flags.derSig <;> cases signature.isEmpty <;>
    cases isValidSignatureEncoding signature <;> rfl

/-- The key-hash answer is true exactly if the hash matches and the
signature answer is true. -/
theorem passes_keyHashAnswer {mode : SigVersion} {signature key : List UInt8} :
    passes (keyHashAnswer flags ctx mode hash signature key) =
      (decide (Hash160.hash160 key = hash) &&
        passes (checkSigAnswer flags ctx mode (payToPubKeyHashScript hash) signature key)) := by
  unfold keyHashAnswer
  split_ifs with same <;> simp [same, passes]

/-! ## Bare outputs -/

/-- With the operands on the stack the unlocking script left, a bare output
returns the script's answer and then applies the witness rule. -/
theorem verifyScript_answer (ask : Answers flags ctx .base lock items answer)
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] = .ok (items ++ rest))
    (room : rest.length ≤ 900)
    (plain : witnessProgram? lock = none ∧ isPayToScriptHash lock = false) :
    verifyScript flags ctx sig lock witness =
      (answerVerdict answer).bind fun _ => witnessUnused flags witness := by
  unfold verifyScript verifyLegacyStacks
  rw [first]
  dsimp only
  rw [ask rest room, plain.1, plain.2]
  rcases answer with error | _ | _
  · rfl
  · rfl
  cases on : flags.witness <;> cases witness <;>
    simp [Except.map, encodeBool, castToBool, bind, Except.bind, answerVerdict, witnessUnused, on]

/-! ## P2SH outputs -/

/-- The P2SH output for a script hash: OP_HASH160, the hash and OP_EQUAL. -/
def payToScriptHashScript (hash : List UInt8) : List UInt8 := [0xa9, 0x14] ++ hash ++ [0x87]

/-- The legacy pass of a P2SH output compares the redeem script's hash. It
leaves the stack of the unlocking script on a match. -/
theorem legacy_scriptHash (size : hash.length = 20) (room : rest.length ≤ 900)
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] =
      .ok (redeem :: rest)) :
    verifyLegacyStacks flags (ctx.signatureChecker none none) sig (payToScriptHashScript hash) =
      if Hash160.hash160 redeem = hash then .ok (redeem :: rest) else .error .evalFalse := by
  unfold verifyLegacyStacks payToScriptHashScript
  rw [first]
  dsimp only
  rw [eval_scriptHashScript flags _ rest size room]
  split_ifs with same <;> simp [same, encodeBool, castToBool]

/-- A P2SH output whose redeem script has a known answer returns EVAL_FALSE
on a hash mismatch. On a match an active P2SH rule takes the answer, and the
witness rule comes last. -/
theorem verifyScript_scriptHashAnswer (ask : Answers flags ctx .base redeem items answer)
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] =
      .ok (redeem :: (items ++ rest)))
    (push : isPushOnly sig = true) (room : (items ++ rest).length ≤ 900)
    (plain : witnessProgram? redeem = none) (size : hash.length = 20) :
    verifyScript flags ctx sig (payToScriptHashScript hash) witness =
      if Hash160.hash160 redeem = hash then
        (if flags.p2sh then answerVerdict answer else .ok ()).bind
          fun _ => witnessUnused flags witness
      else .error .evalFalse := by
  unfold verifyScript
  rw [legacy_scriptHash size room first]
  by_cases same : Hash160.hash160 redeem = hash
  swap
  · rw [ite_eq_right same, ite_eq_right same]
    rfl
  have short : rest.length ≤ 900 := by simp only [List.length_append] at room; omega
  have bare : witnessProgram? (payToScriptHashScript hash) = none :=
    witnessProgram?_scriptHashScript hash
  have yes : isPayToScriptHash (payToScriptHashScript hash) = true :=
    isPayToScriptHash_scriptHashScript size
  rw [ite_eq_left same, ite_eq_left same, bare, yes]
  have inner : verifyPayToScriptHash flags ctx sig witness (redeem :: (items ++ rest)) =
      (answerVerdict answer).map fun _ => false := by
    unfold verifyPayToScriptHash
    rw [push]
    dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ask rest short, plain]
    rcases answer with error | _ | _
    · rfl
    · rfl
    cases flags.witness <;> rfl
  cases p2sh : flags.p2sh
  · cases on : flags.witness <;> cases witness <;>
      simp [bind, Except.bind, witnessUnused, on]
  simp only [bind, Except.bind, Bool.and_true, ↓reduceIte, inner]
  rcases answer with error | _ | _ <;> cases on : flags.witness <;> cases witness <;>
    simp [Except.map, answerVerdict, witnessUnused, on]

/-! ## Witness programs -/

/-- A witness program has at most 42 bytes and never starts with OP_HASH160,
so it is not P2SH. -/
theorem witnessProgram_shape (shape : witnessProgram? lock = some (version, program)) :
    lock.length ≤ 42 ∧ isPayToScriptHash lock = false := by
  match lock with
  | [] | [_] => cases shape
  | op :: size :: tail =>
    simp only [witnessProgram?] at shape
    by_cases valid : 4 ≤ (op :: size :: tail).length ∧ (op :: size :: tail).length ≤ 42 ∧
        (op = 0 ∨ (0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60)) ∧
        size.toNat + 2 = (op :: size :: tail).length
    · have ne : op ≠ 0xa9 := by
        rintro rfl
        exact absurd valid.2.2.1 (by decide)
      exact ⟨valid.2.1, by simp [isPayToScriptHash, ne]⟩
    rw [ite_eq_right valid] at shape
    cases shape

/-- A native witness program with an empty unlocking script needs a true
top after the legacy pass. The witness rule, if active, then hands the
verdict to the program. -/
theorem verifyScript_nativeProgram (native : witnessProgram? lock = some (version, program))
    (legacy : eval flags .base (ctx.signatureChecker none none) 0 lock [] = .ok (top :: rest)) :
    verifyScript flags ctx [] lock witness =
      if castToBool top then
        if flags.witness then verifyWitnessProgram flags ctx witness version program false
        else .ok ()
      else .error .evalFalse := by
  have plain := (witnessProgram_shape native).2
  unfold verifyScript verifyLegacyStacks
  rw [Interpreter.eval_nil]
  dsimp only
  rw [legacy, native, plain]
  cases truth : castToBool top
  · simp [bind, Except.bind, truth]
  cases on : flags.witness
  · simp [bind, Except.bind, truth]
  cases result : verifyWitnessProgram flags ctx witness version program false <;>
    simp [bind, Except.bind, Except.map, truth, result]

/-- With the witness rule active, a native witness program rejects every
nonempty unlocking script. -/
theorem verifyScript_nativeMalleated (native : witnessProgram? lock = some (version, program))
    (on : flags.witness = true) (extra : sig ≠ []) :
    spendVerdict (verifyScript flags ctx sig lock witness) = false := by
  unfold verifyScript
  rw [native, on]
  cases verifyLegacyStacks flags (ctx.signatureChecker none none) sig lock <;>
    simp [bind, Except.bind, extra, spendVerdict]

/-- A P2SH output around a witness program first compares the redeem
script's hash. Under P2SH the redeem script must leave a true top. An active
witness rule then requires the unlocking script to be the canonical push of
the redeem script and hands the verdict to the program. -/
theorem verifyScript_nestedProgram (nested : witnessProgram? redeem = some (version, program))
    (first : eval flags .base (ctx.signatureChecker none none) 0 sig [] =
      .ok (redeem :: items))
    (push : isPushOnly sig = true) (room : items.length ≤ 900)
    (inner : eval flags .base (ctx.signatureChecker none none) 0 redeem items =
      .ok (top :: rest))
    (size : hash.length = 20) :
    verifyScript flags ctx sig (payToScriptHashScript hash) witness =
      if Hash160.hash160 redeem = hash then
        if flags.p2sh then
          if castToBool top then
            if flags.witness then
              if sig = pushEncoding redeem then
                verifyWitnessProgram flags ctx witness version program true
              else .error .witnessMalleatedP2sh
            else .ok ()
          else .error .evalFalse
        else witnessUnused flags witness
      else .error .evalFalse := by
  unfold verifyScript
  rw [legacy_scriptHash size room first]
  by_cases found : Hash160.hash160 redeem = hash
  swap
  · rw [ite_eq_right found, ite_eq_right found]
    rfl
  have bare : witnessProgram? (payToScriptHashScript hash) = none :=
    witnessProgram?_scriptHashScript hash
  have yes : isPayToScriptHash (payToScriptHashScript hash) = true :=
    isPayToScriptHash_scriptHashScript size
  rw [ite_eq_left found, ite_eq_left found, bare, yes]
  cases p2sh : flags.p2sh
  · cases on : flags.witness <;> cases witness <;>
      simp [bind, Except.bind, witnessUnused, on]
  simp only [bind, Except.bind, Bool.and_true, ↓reduceIte, verifyPayToScriptHash, push,
    Bool.not_true, Bool.false_eq_true, inner, nested]
  cases truth : castToBool top
  · cases on : flags.witness <;> simp
  cases on : flags.witness
  · simp
  by_cases canonical : sig = pushEncoding redeem
  · cases result : verifyWitnessProgram flags ctx witness version program true <;>
      simp [Except.map, result, canonical]
  simp [canonical]

/-- The version 0 key-hash program takes exactly two witness items. An item
above 520 bytes fails before the key-hash answer. -/
theorem verifyWitnessProgram_keyHashAnswer {signature key : List UInt8}
    (size : program.length = 20) :
    verifyWitnessProgram flags ctx [signature, key] 0 program wrapped =
      if 520 < signature.length ∨ 520 < key.length then .error (.script .pushSize)
      else answerVerdict (keyHashAnswer flags ctx .witnessV0 program signature key) := by
  have run := keyHash_answers (flags := flags) (ctx := ctx) (version := .witnessV0)
    (signature := signature) (pubkey := key) size (by decide) [] (by simp)
  have code : payToWitnessKeyHashScript program = payToPubKeyHashScript program := rfl
  have order : (520 < key.length ∨ 520 < signature.length) ↔
      (520 < signature.length ∨ 520 < key.length) := or_comm
  simp only [verifyWitnessProgram, ↓reduceIte, size, List.length_cons, List.length_nil,
    executeWitnessScript, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, reduceCtorEq, false_and, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, decide_eq_true_eq, code, order, Nat.reduceEqDiff, Nat.reduceAdd]
  split_ifs
  · rfl
  simp only [List.cons_append, List.nil_append] at run
  rw [run]
  rcases keyHashAnswer flags ctx .witnessV0 program signature key with _ | _ | _ <;> rfl

/-- The version 0 key-hash program rejects a witness that does not have two
items. -/
theorem verifyWitnessProgram_keyHashCount (size : program.length = 20)
    (count : witness.length ≠ 2) :
    verifyWitnessProgram flags ctx witness 0 program wrapped = .error .witnessProgramMismatch := by
  simp [verifyWitnessProgram, size, count]

/-- The version 0 script program checks the last witness item against its
SHA-256 commitment and each other item against the 520-byte limit. The
script's answer decides the rest when its operands are the whole stack. The
operands are listed from the top. -/
theorem verifyWitnessProgram_scriptAnswer
    (ask : Answers flags ctx .witnessV0 redeem items answer) (size : program.length = 32) :
    verifyWitnessProgram flags ctx (items.reverse ++ [redeem]) 0 program wrapped =
      if Sha256.sha256 redeem = program then
        if items.any (520 < ·.length) then .error (.script .pushSize) else answerVerdict answer
      else .error .witnessProgramMismatch := by
  have run := ask [] (by simp)
  rw [List.append_nil] at run
  simp only [verifyWitnessProgram, ↓reduceIte, size, List.getLast?_concat, List.dropLast_concat,
    List.reverse_reverse, executeWitnessScript, reduceCtorEq, false_and]
  split_ifs
  · rfl
  · rw [run]
    rcases answer with _ | _ | _ <;> rfl
  rfl

/-- Extra witness items below the operands cannot help a version 0 script
program. The clean stack rule rejects even a true answer. -/
theorem verifyWitnessProgram_scriptExtra
    (ask : Answers flags ctx .witnessV0 redeem items answer) (size : program.length = 32)
    (extra : rest ≠ []) (room : rest.length ≤ 900) :
    spendVerdict (verifyWitnessProgram flags ctx ((items ++ rest).reverse ++ [redeem]) 0 program
      wrapped) = false := by
  have run := ask rest room
  simp only [verifyWitnessProgram, ↓reduceIte, size, List.getLast?_concat, List.dropLast_concat,
    List.reverse_reverse, executeWitnessScript, reduceCtorEq, false_and]
  split_ifs
  · rfl
  · rw [run]
    cases rest with
    | nil => exact absurd rfl extra
    | cons => rcases answer with _ | _ | _ <;> rfl
  rfl

end BtcLean.Impl.ISA.Spend
