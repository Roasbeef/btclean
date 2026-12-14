import BtcLean.Impl.ISA.Spend.Nops

/-!
  # A positive constant after a bounded OP_NOP prefix

  A leading OP_NOP cannot be a witness version or OP_HASH160.
  With no prefix the single opcode is too short for either template.

  Checked claims:
  * Neither template matches for any prefix length.
  * Up to 201 OP_NOPs followed by OP_1 through OP_16 with up to 201
    OP_NOPs in the unlocking script accept unless the witness is unexpected.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {count : Nat} {op : UInt8}

/-- A script of OP_NOPs followed by a single byte is neither P2SH
nor a witness program, regardless of the final byte. -/
theorem noTemplates (count : Nat) (op : UInt8) :
    isPayToScriptHash (List.replicate count 97 ++ [op]) = false ∧
      witnessProgram? (List.replicate count 97 ++ [op]) = none := by
  cases count with
  | zero => exact ⟨rfl, rfl⟩
  | succ k =>
    rw [List.replicate_succ, List.cons_append]
    generalize List.replicate k (97 : UInt8) ++ [op] = tail
    cases tail with
    | nil => exact ⟨rfl, rfl⟩
    | cons size rest =>
      simp [isPayToScriptHash, witnessProgram?]

/-- Legal OP_NOPs in both scripts leave the same verdict as the
positive constant alone, including the unexpected witness check. -/
theorem verifyScript_bothNops (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) {n first : Nat}
    (legal : first ≤ 201) (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    verifyScript flags ctx (List.replicate first 97)
      (List.replicate count 97 ++ [op]) witness =
      if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok () := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  obtain ⟨p2sh, program⟩ := noTemplates count op
  simp only [verifyScript, verifyLegacyStacks, eval_nops flags _ (stack := []) (by decide) legal,
    eval_positiveNops flags _ limit pos bound opcode, truth, ↓reduceIte, p2sh, program]
  cases flags.witness <;> cases flags.p2sh <;> rfl

/-- The selected input with legal OP_NOPs in scriptSig and before
a positive constant in scriptPubKey passes exactly when its witness
is empty or witness enforcement is disabled. -/
theorem scriptCheck_bothNops (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {n first : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = List.replicate first 97)
    (pk : coin.output.scriptPubKey.code.val = List.replicate count 97 ++ [op])
    (legal : first ≤ 201) (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_bothNops flags _ _ legal limit pos bound opcode]
  cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

/-- The bounded prefix leaves the same verdict as the positive
constant alone, including the unexpected witness check. -/
theorem verifyScript_positiveNops (flags : Flags) (ctx : SpendContext)
    (witness : List (List UInt8)) {n : Nat} (limit : count ≤ 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    verifyScript flags ctx [] (List.replicate count 97 ++ [op]) witness =
      if flags.witness && !witness.isEmpty then .error .witnessUnexpected else .ok () := by
  exact verifyScript_bothNops flags ctx witness (first := 0) (by decide) limit pos bound opcode

/-- The selected input with an empty scriptSig and a bounded OP_NOP
prefix before a positive constant passes exactly when its witness
is empty or witness enforcement is disabled. -/
theorem scriptCheck_positiveNops (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {n : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  rw [scriptCheck_eq flags ordered selected spent, sig, pk,
    verifyScript_positiveNops flags _ _ limit pos bound opcode]
  cases flags.witness <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
