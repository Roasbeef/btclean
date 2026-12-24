import BtcLean.Impl.ISA.Spend.WitnessRules
import BtcLean.Script.Spend.ScriptPathSpend

/-!
  # P2TR key path and single-key tapscript

  A Taproot output pays to a version 1 program of 32 bytes. After any annex
  is removed, one remaining witness item is a key-path signature. Otherwise
  the last two items are a script and its control block. This module gives
  both verdicts for a selected input. The script path covers the leaf
  `<key> OP_CHECKSIG`.

  The tapscript answer differs from the ECDSA one. An empty key is an error,
  a failed Schnorr check is an error rather than false, and a key of another
  length accepts every nonempty signature. The signature budget never runs
  out here, because the witness itself supplies at least 50 units.

  Checked claims:
  * With WITNESS and TAPROOT active and an empty unlocking script, the
    output passes exactly if the program is a true stack item and the
    Taproot check accepts. Without either rule only the program matters.
  * The key path is one Schnorr check under the program, with the annex.
  * The leaf `<key> OP_CHECKSIG` needs the commitment, a signature of at
    most 520 bytes and a true tapscript answer, for a key of any length up
    to 520.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {key : Token} {flags : Flags} {ctx : SpendContext} {annex : Option (List UInt8)}
  {leaf : Hash256} {weight : Int} {program script signature control : List UInt8}
  {witness : List (List UInt8)}

/-! ## The output -/

/-- The script of a version 1 witness program: OP_1 and a push of the
program. -/
def versionOneScript (program : List UInt8) : List UInt8 := 0x51 :: pushEncoding program

/-- A version 1 program of 32 bytes is recognized with its bytes. -/
theorem witnessProgram_versionOne (size : program.length = 32) :
    witnessProgram? (versionOneScript program) = some (1, program) := by
  simp [witnessProgram?, versionOneScript, pushEncoding, size]

/-- Running the output script leaves the program above the pushed version. -/
theorem eval_versionOne (flags : Flags) (checker : SignatureChecker)
    (size : program.length = 32) :
    ∃ rest, eval flags .base checker 0 (versionOneScript program) [] = .ok (program :: rest) := by
  have bytes : versionOneScript program = 0x51 :: UInt8.ofNat program.length :: program := by
    rw [versionOneScript, pushEncoding_of_length_le (by omega)]
  rw [bytes, eval_witnessProgramScript (op := 0x51) (program := program) _ _ (by decide)
    (by decide) (by omega)]
  exact ⟨_, rfl⟩

/-- A Taproot output with an empty unlocking script passes exactly if the
program is a true stack item and, with both rules active, the Taproot check
accepts the witness. -/
theorem scriptCheck_taproot (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionOneScript program)
    (size : program.length = 32) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness || !flags.taproot ||
        spendVerdict (verifyTaproot flags (inputSpend coins i tx) (tx.inputWitness i)
          program))) := by
  obtain ⟨_, run⟩ := eval_versionOne flags
    ((inputSpend coins i tx).signatureChecker none none) size
  rw [scriptCheck_eq flags ordered selected spent, unlock, pk,
    verifyScript_nativeProgram (witnessProgram_versionOne size) run]
  cases castToBool program
  · rfl
  cases flags.witness
  · rfl
  cases active : flags.taproot <;>
    simp [verifyWitnessProgram, size, active, spendVerdict]

/-! ## Key path -/

/-- One witness item besides the annex is a key-path signature. The Taproot
check is the Schnorr check under the program, which commits to the annex. -/
theorem verifyTaproot_keyPath (shape : Taproot.stripAnnex witness = [signature]) :
    verifyTaproot flags ctx witness program =
      ctx.checkSchnorrSignature (Taproot.annex? witness) none signature program := by
  simp [verifyTaproot, shape]

/-- A key-path spend passes exactly if the program is a true stack item and,
with both rules active, the Schnorr check under the program succeeds. -/
theorem scriptCheck_keyPath (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionOneScript program)
    (size : program.length = 32)
    (shape : Taproot.stripAnnex (tx.inputWitness i) = [signature]) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness || !flags.taproot ||
        spendVerdict ((inputSpend coins i tx).checkSchnorrSignature
          (Taproot.annex? (tx.inputWitness i)) none signature program))) := by
  rw [scriptCheck_taproot flags ordered selected spent unlock pk size, verifyTaproot_keyPath shape]

/-! ## Single-key tapscript -/

/-- One tapscript signature check with enough budget and no executed
OP_CODESEPARATOR. An empty key is PUBKEYTYPE. An empty signature is false. A
32-byte key asks for a Schnorr check, whose failure is an error. Any other
key accepts the signature. -/
def tapscriptAnswer (ctx : SpendContext) (annex : Option (List UInt8)) (leaf : Hash256)
    (signature key : List UInt8) : Except ScriptError Bool :=
  if key = [] then .error .pubkeyType
  else if signature = [] then .ok false
  else if key.length = 32 then
    ((ctx.signatureChecker annex (some leaf)).checkSchnorr signature key 0xFFFFFFFF).map
      fun _ => true
  else .ok true

/-- The scan for OP_SUCCESSx reads both tokens of `<key> OP_CHECKSIG` and
finds none. -/
theorem KeyScript.scan (lock : KeyScript script key) :
    OpSuccessScan.scan script = .exhausted := by
  have push := lock.2.2.1
  obtain ⟨tail, rfl, read⟩ := lock.read
  have ordinary : isOpSuccess key.opcode = false := by
    simp only [isOpSuccess, decide_eq_false_iff_not]
    omega
  rw [OpSuccessScan.scan_eq_iff]
  refine ⟨[], ?_, trivial⟩
  refine Relation.ReflTransGen.head (b := [0xac]) ⟨ordinary, _, read⟩ ?_
  exact Relation.ReflTransGen.single ⟨by decide, _, rfl⟩

/-- With at least 50 units of budget, the tapscript `<key> OP_CHECKSIG`
replaces the signature with its tapscript answer. -/
theorem KeyScript.evalTapscript (lock : KeyScript script key) (budget : 50 ≤ weight) :
    eval flags .tapscript (ctx.signatureChecker annex (some leaf)) weight script [signature] =
      (tapscriptAnswer ctx annex leaf signature key.data).map fun ok => [encodeBool ok] := by
  obtain ⟨_, _, push, bound⟩ := id lock
  obtain ⟨tail, rfl, read⟩ := lock.read
  have last : Token.read 0xac [] = some (⟨0xac, []⟩, []) := Token.read_of_lt (by decide) []
  have enough : ¬ weight - 50 < 0 := by omega
  simp only [eval, evalState, SigVersion.isPreTapscript, Bool.false_and, Bool.false_eq_true,
    ite_false]
  rw [run_cons_of_read _ read, step_push push bound rfl (by simp [ExecState.initial])]
  dsimp only
  rw [run_cons_of_read _ last, step_tapscript_exec rfl rfl (by simp) rfl]
  simp only [show Opcode.ofByte 0xac = .checkSig false from rfl, execute, checkSig,
    ExecState.initial, checkSignature, codeSeparatorPosition]
  unfold tapscriptAnswer
  by_cases keyless : key.data = []
  · cases signature <;> simp [keyless, enough, bind, Except.bind, Except.map]
  by_cases unsigned : signature = []
  · simp [keyless, unsigned, bind, Except.bind, Except.map, checkStackSize, run_nil]
  have signed : signature.isEmpty = false := by simpa using unsigned
  by_cases width : key.data.length = 32
  · cases check : (ctx.signatureChecker annex (some leaf)).checkSchnorr signature key.data
        0xFFFFFFFF <;>
      simp [keyless, unsigned, signed, width, enough, check, bind, Except.bind, Except.map,
        checkStackSize, run_nil]
  simp [keyless, unsigned, signed, width, enough, bind, Except.bind, Except.map, checkStackSize,
    run_nil]

/-- The tapscript execution of `<key> OP_CHECKSIG` rejects a signature above
520 bytes and otherwise returns the verdict of its answer. -/
theorem KeyScript.tapscript (lock : KeyScript script key) (budget : 50 ≤ weight) :
    executeWitnessScript flags .tapscript (ctx.signatureChecker annex (some leaf)) weight script
        [signature] =
      if 520 < signature.length then .error (.script .pushSize)
      else answerVerdict (tapscriptAnswer ctx annex leaf signature key.data) := by
  simp only [executeWitnessScript, lock.scan, reduceCtorEq, and_false, ↓reduceIte,
    List.length_cons, List.length_nil, List.any_cons, List.any_nil, Bool.or_false,
    decide_eq_true_eq, lock.evalTapscript budget, zero_add, Nat.not_ofNat_lt_one]
  split_ifs
  · rfl
  rcases tapscriptAnswer ctx annex leaf signature key.data with _ | _ | _ <;> rfl

/-- A script-path witness for the leaf `<key> OP_CHECKSIG` first needs the
commitment. Then the leaf runs with the annex and its own leaf hash. A
control block of the wrong size has its own error. -/
theorem verifyTaproot_pubKey (shape : Taproot.stripAnnex witness = [signature, script, control])
    (lock : KeyScript script key)
    (known : ∀ block, Taproot.ControlBlock.parse control = some block →
      block.leafVersion = tapscriptLeafVersion) :
    verifyTaproot flags ctx witness program =
      if Taproot.ControlBlock.parse control = none then .error .taprootWrongControlSize
      else if Taproot.verifyScriptPath program control script then
        if 520 < signature.length then .error (.script .pushSize)
        else answerVerdict (tapscriptAnswer ctx (Taproot.annex? witness)
          (tapleafHash tapscriptLeafVersion script) signature key.data)
      else .error .witnessProgramMismatch := by
  unfold verifyTaproot
  rw [shape]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  cases parsed : Taproot.ControlBlock.parse control with
  | none => rfl
  | some block =>
    simp only [reduceCtorEq, ↓reduceIte, known block parsed]
    cases Taproot.verifyScriptPath program control script
    · rfl
    exact lock.tapscript (by omega)

/-- A script-path spend of the leaf `<key> OP_CHECKSIG` passes exactly if the
program is a true stack item and, with both rules active, the control block
proves the commitment, the signature has at most 520 bytes and its tapscript
answer is true. -/
theorem scriptCheck_tapscriptPubKey (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionOneScript program)
    (size : program.length = 32)
    (shape : Taproot.stripAnnex (tx.inputWitness i) = [signature, script, control])
    (lock : KeyScript script key)
    (known : ∀ block, Taproot.ControlBlock.parse control = some block →
      block.leafVersion = tapscriptLeafVersion) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness || !flags.taproot ||
        (Taproot.verifyScriptPath program control script && decide (signature.length ≤ 520) &&
          passes (tapscriptAnswer (inputSpend coins i tx) (Taproot.annex? (tx.inputWitness i))
            (tapleafHash tapscriptLeafVersion script) signature key.data)))) := by
  rw [scriptCheck_taproot flags ordered selected spent unlock pk size,
    verifyTaproot_pubKey shape lock known]
  congr 2
  by_cases parsed : Taproot.ControlBlock.parse control = none
  · rw [ite_eq_left parsed,
      Taproot.verifyScriptPath_eq_false_of_parse_eq_none program script parsed]
    rfl
  rw [ite_eq_right parsed]
  cases Taproot.verifyScriptPath program control script
  · rfl
  by_cases long : 520 < signature.length
  · simp [long, spendVerdict]
  simp [long, spendVerdict_answer, not_lt.mp long]

end BtcLean.Impl.ISA.Spend
