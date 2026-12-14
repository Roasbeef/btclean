import BtcLean.Impl.ISA.Spend.Constants
import BtcLean.Script.Interpreter.Skip

/-!
  # The selected input spends a single nonempty data push

  A successful one-token push puts precisely its data on the empty
  stack. The first opcode excludes both script templates. The truth
  of the data and any unexpected witness determine the verdict.

  Checked claims:
  * No nonempty single push is a P2SH script or a witness program.
  * False data, including negative zero, fails before any witness test.
  * True data passes unless a nonempty witness is unexpected.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8} {token : Token}

/-- A read with a nonempty payload starts with a direct length above
zero or one of the three explicit length opcodes. -/
theorem pushOpcode (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) : op ≠ 0 ∧ op.toNat ≤ 78 := by
  constructor
  · intro zero
    subst op
    have h : Token.read 0 tail = some (⟨0, []⟩, tail) := by
      simp [Token.read, Token.directPushLength, Token.lengthFieldSize,
        Serialize.decodeBitVecLE]
    rw [h] at parse
    cases parse
    exact (Nat.lt_irrefl 0 pos)
  · by_contra! high
    rw [Token.read_of_lt high] at parse
    cases parse
    exact Nat.lt_irrefl 0 pos

/-- A nonempty single push cannot be P2SH or a native witness program. -/
theorem pushNoTemplates (parse : Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) :
    isPayToScriptHash (op :: tail) = false ∧ witnessProgram? (op :: tail) = none := by
  obtain ⟨nz, hi⟩ := pushOpcode parse pos
  have ne : op ≠ 0xa9 := by
    intro eq
    rw [eq] at hi
    exact absurd hi (by decide)
  constructor
  · simp [isPayToScriptHash, ne]
  · cases tail with
    | nil => rfl
    | cons b rest => simp [witnessProgram?, nz, show ¬81 ≤ op.toNat by omega]

/-- One push with a legal payload uses at most five additional bytes
and therefore fits below the script size limit. -/
theorem payloadLength (parse : Token.read op tail = some (token, []))
    (size : token.data.length ≤ 520) : (op :: tail).length ≤ 10000 := by
  have count := (Token.read_consumes parse).2.2.2
  rw [← count, List.length_nil, Nat.add_zero, Token.byteSize, Token.lengthFieldSize]
  split_ifs <;> omega

/-- The base evaluator leaves only the payload for any legal single push. -/
theorem eval_payload (flags : Flags) (checker : SignatureChecker)
    (parse : Token.read op tail = some (token, [])) (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    eval flags .base checker 0 (op :: tail) [] = .ok [token.data] := by
  have code : token.opcode.toNat ≤ 78 := by
    rw [(Token.read_consumes parse).1]
    exact (pushOpcode parse pos).2
  simp only [eval, evalState]
  simp only [List.length_cons] at small
  rw [ite_eq_right (by simp; omega), run_cons_of_read _ parse,
    step_push code size rfl (by simp [ExecState.initial])]
  simp [run_nil, ExecState.initial, Except.map]

/-- The verifier rejects a false payload first. Only a true payload
can reach the test for an unexpected witness. -/
theorem verifyScript_payload (flags : Flags) (ctx : SpendContext) (witness : List (List UInt8))
    (parse : Token.read op tail = some (token, [])) (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    verifyScript flags ctx [] (op :: tail) witness =
      if castToBool token.data then
        if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok ()
      else .error .evalFalse := by
  obtain ⟨no, miss⟩ := pushNoTemplates parse pos
  simp only [verifyScript, verifyLegacyStacks, Interpreter.eval_nil,
    eval_payload flags _ parse small pos size, no, miss]
  cases castToBool token.data <;> cases flags.witness <;> cases flags.p2sh <;> rfl

/-- With empty unlocking script the selected spend accepts exactly
when the push casts to true and the witness rule permits the input. -/
theorem scriptCheck_payload (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = []) (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (parse : Token.read op tail = some (token, [])) (small : (op :: tail).length ≤ 10000)
    (pos : 0 < token.data.length) (size : token.data.length ≤ 520) :
    scriptCheck flags coins i tx =
      (castToBool token.data && !(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_payload flags _ _ parse small pos size]
  cases castToBool token.data <;> cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
