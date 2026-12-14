import BtcLean.Impl.ISA.Spend.Malformed
import BtcLean.Impl.ISA.Spend.Disabled
import BtcLean.Impl.ISA.Spend.Invalid
import BtcLean.Impl.ISA.Spend.Underflow

/-!
  # First-token failure in a nonempty unlocking script

  A failing scriptSig stops base verification before the spent
  script, witness or signature checker can influence the result.

  Checked claims:
  * For any suffix within the script size limit, a truncated first
    push, disabled byte, invalid or VERIF byte, or one of 48 initial
    stack operations rejects the selected transaction input.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {op : UInt8} {tail : List UInt8} {code : Nat}

/-- Four initial failures with the status reported by Core. -/
def FirstFailure (op : UInt8) (tail : List UInt8) (code : Nat) : Prop :=
  (Token.read op tail = none ∧ code = 15) ∨
  ((Opcode.ofByte op).isDisabled = true ∧ code = 16) ∨
  (InvalidOrVerIf op ∧ code = 15) ∨ (op ∈ stackUsers ∧ code = 17)

/-- All four failures reject the unlocking script before it can
supply a stack to the locking script. -/
theorem verifyScript_badUnlock (flags : Flags) (ctx : SpendContext)
    (locking : List UInt8) (witness : List (List UInt8)) (bad : FirstFailure op tail code)
    (size : (op :: tail).length ≤ 10000) :
    ∃ err, verifyScript flags ctx (op :: tail) locking witness = .error (.script err) := by
  have rejected : ∃ e, eval flags .base (ctx.signatureChecker none none) 0 (op :: tail) [] =
      .error e := by
    rcases bad with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨_, eval_malformed flags _ _ h size⟩
    · exact ⟨_, eval_disabled flags _ _ h size⟩
    · exact ⟨_, eval_invalid flags _ _ h size⟩
    · exact ⟨_, eval_underflow flags _ h size⟩
  obtain ⟨err, failed⟩ := rejected
  refine ⟨err, ?_⟩
  simp only [verifyScript, verifyLegacyStacks, failed]
  rfl

/-- A first-token failure in the selected input's unlocking script
rejects it for any spent script and witness. -/
theorem scriptCheck_badUnlock (flags : Flags) {coins : List Coin} {i : Nat} {tx : Tx}
    {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = op :: tail)
    (bad : FirstFailure op tail code) (size : (op :: tail).length ≤ 10000) :
    scriptCheck flags coins i tx = false := by
  rw [scriptCheck_eq flags ordered selected spent, sig]
  obtain ⟨_, failed⟩ := verifyScript_badUnlock flags ⟨coins.map Coin.output, i, tx⟩
    coin.output.scriptPubKey.code.val (tx.inputWitness i) bad size
  rw [failed]
  rfl

end BtcLean.Impl.ISA.Spend
