import BtcLean.Impl.ISA.Spend.PositiveNops

/-!
  # Numeric inputs with P2SH and witness checks

  Checked claims:
  * A nonempty sequence of OP_NOPs matches neither template.
  * A positive number in scriptSig and a separately bounded sequence
    of OP_NOPs in scriptPubKey succeed unless a witness is unexpected.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

/-- Neither the P2SH predicate nor the witness predicate matches
a nonempty locking script consisting entirely of OP_NOPs. -/
theorem noNopTemplates (k : Nat) :
    isPayToScriptHash (List.replicate (k + 1) 97) = false ∧
      witnessProgram? (List.replicate (k + 1) 97) = none := by
  rw [List.replicate_succ']
  exact noTemplates k 97

/-- After a legal prefix and a positive constant in scriptSig, one
through 201 OP_NOPs in the spent output preserve that number. The
selected input fails exactly when it supplies an unexpected witness. -/
theorem scriptCheck_savedNops (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin} {op : UInt8} {count n k : Nat}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (pk : coin.output.scriptPubKey.code.val = List.replicate (k + 1) 97)
    (limit : count ≤ 201) (legal : k < 201)
    (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n) :
    scriptCheck flags coins i tx = (!(flags.witness && !(tx.inputWitness i).isEmpty)) := by
  have truth : castToBool (ScriptNum.encode n) = true := by
    interval_cases n <;> decide +kernel
  obtain ⟨p2sh, program⟩ := noNopTemplates k
  rw [scriptCheck_eq flags ordered selected spent, sig, pk]
  simp only [verifyScript, verifyLegacyStacks, eval_positiveNops flags _ limit pos bound opcode,
    eval_nops flags _ (stack := [ScriptNum.encode n]) (by simp) (show k + 1 ≤ 201 from legal),
    truth, ↓reduceIte, p2sh, program]
  cases flags.witness <;> cases flags.p2sh <;> cases (tx.inputWitness i).isEmpty <;> rfl

end BtcLean.Impl.ISA.Spend
