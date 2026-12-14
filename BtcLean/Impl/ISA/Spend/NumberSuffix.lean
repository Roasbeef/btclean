import BtcLean.Impl.ISA.Spend.ZeroNops

/-!
  # Spending a positive constant followed by OP_NOPs

  OP_NOP cannot be a valid witness program length byte. The first
  opcode is a small constant and cannot be OP_HASH160.

  Checked claims:
  * The locking script matches neither special template.
  * With an empty unlocking script and at most 201 OP_NOPs, the
    selected input succeeds unless the witness is unexpected.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {n count : Nat}

/-- A positive constant followed by any number of OP_NOPs is neither
a P2SH script nor a witness program. -/
theorem noTemplates_numberSuffix (count : Nat) (opcode : op.toNat = 80 + n) (bound : n ≤ 16) :
    isPayToScriptHash (op :: List.replicate count 97) = false ∧
      witnessProgram? (op :: List.replicate count 97) = none := by
  have ne : op ≠ 0xa9 := by
    intro eq
    rw [eq] at opcode
    change 169 = 80 + n at opcode
    omega
  constructor
  · simp [isPayToScriptHash, ne]
  cases count with
  | zero => rfl
  | succ k =>
    rw [List.replicate_succ, witnessProgram?, ite_eq_right (by
      simp only [show (97 : UInt8).toNat = 97 by decide]
      omega)]

/-- The empty unlocking script and positive locking constant with
a legal OP_NOP suffix succeed unless the witness is unexpected. -/
theorem verifyScript_numberSuffix (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    verifyScript flags ctx [] (op :: List.replicate count 97) witness =
      if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok () := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  obtain ⟨p2sh, program⟩ := noTemplates_numberSuffix count opcode bound
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
    eval_numberSuffix flags _ limit pos bound opcode, truth, ↓reduceIte, p2sh, program]
  cases flags.witness <;> cases flags.p2sh <;> rfl

/-- The selected input with empty scriptSig and OP_1 through OP_16
followed by at most 201 OP_NOPs passes precisely when witness checks
are off or the selected witness is empty. -/
theorem scriptCheck_numberSuffix (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = op :: List.replicate count 97)
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_numberSuffix flags _ _ limit pos bound opcode]
  cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
