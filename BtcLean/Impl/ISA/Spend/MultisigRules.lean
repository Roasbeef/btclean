import BtcLean.Impl.ISA.Spend.MultisigScript
import BtcLean.Impl.ISA.Spend.WitnessRules

/-!
  # Bare, P2SH and P2WSH multisig

  An m-of-n spend supplies one extra item, `m` signatures and, outside the
  bare form, the script. Each theorem reads the selected input and coin and
  reduces `scriptCheck` to one multisig answer. `passes_multisigAnswer_iff`
  then turns the answer into signatures that verify in order against some
  of the keys.

  The unlocking pushes keep their original opcodes and may be empty. A bare
  or P2SH unlocking script with 20 or more pushes can exceed 10,000 bytes,
  so its size is a hypothesis.

  Checked claims:
  * A bare spend passes exactly if its multisig answer is true and no witness
    is unexpected.
  * P2SH adds the redeem script's hash. Without the P2SH rule only the hash
    matters.
  * P2WSH, native or nested, needs the committed SHA-256 and operands of at
    most 520 bytes. The script code is the witness script with no signature
    removed.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Script.Interpreter

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {extra redeem : Token} {pushes keys : List Token} {flags : Flags} {ctx : SpendContext}
  {wrapped : Bool} {program hash script dummy : List UInt8} {sigs : List (List UInt8)}

/-! ## Bare and P2SH -/

/-- An extra item and `m` signatures spend a bare m-of-n output exactly if
the multisig answer is true and no witness is unexpected. The script code is
the output script. -/
theorem scriptCheck_multisigAnswer (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val (extra :: pushes))
    (fits : input.scriptSig.code.val.length ≤ 10000)
    (lock : MultisigScript coin.output.scriptPubKey.code.val pushes.length keys) :
    scriptCheck flags coins i tx =
      (passes (multisigAnswer flags (inputSpend coins i tx) .base
          coin.output.scriptPubKey.code.val extra.data (pushes.map Token.data)
          (keys.map Token.data)) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_answer flags ordered selected spent unlock fits
    (by have := lock.count_le; simp only [List.length_cons]; omega) (by simp)
    (lock.answers (by simp) (by decide)) lock.noTemplates

/-- An extra item, `m` signatures and an m-of-n redeem script spend a P2SH
output exactly if the redeem script has the committed hash, the multisig
answer is true when P2SH is active, and no witness is unexpected. The script
code is the redeem script. -/
theorem scriptCheck_scriptHashMultisig (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val (extra :: pushes ++ [redeem]))
    (fits : input.scriptSig.code.val.length ≤ 10000)
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (size : hash.length = 20) (lock : MultisigScript redeem.data pushes.length keys) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) &&
        (!flags.p2sh || passes (multisigAnswer flags (inputSpend coins i tx) .base redeem.data
          extra.data (pushes.map Token.data) (keys.map Token.data))) &&
        (!flags.witness || (tx.inputWitness i).isEmpty)) :=
  scriptCheck_scriptHashAnswer flags ordered selected spent unlock fits
    (by have := lock.count_le; simp only [List.length_cons]; omega) (by simp) pk size
    (lock.answers (by simp) (by decide)) lock.noTemplates.1

/-! ## P2WSH -/

/-- The verdict of a 32-byte program for an m-of-n witness script, an extra
item and `m` signatures. -/
theorem verdict_multisigProgram (lock : MultisigScript script sigs.length keys)
    (size : program.length = 32) :
    spendVerdict (verifyWitnessProgram flags ctx (dummy :: sigs ++ [script]) 0 program wrapped) =
      (decide (Sha256.sha256 script = program) && (dummy :: sigs).all (·.length ≤ 520) &&
        passes (multisigAnswer flags ctx .witnessV0 script dummy sigs (keys.map Token.data))) := by
  have rule := verdict_scriptProgram (wrapped := wrapped)
    (lock.answers (flags := flags) (ctx := ctx) (dummy := dummy) rfl
      (show SigVersion.witnessV0 ≠ .tapscript by decide)) size
  rw [show sigs.reverse ++ [dummy] = (dummy :: sigs).reverse by simp, List.reverse_reverse,
    List.all_reverse] at rule
  exact rule

/-- Native P2WSH with an extra item, `m` signatures and an m-of-n witness
script passes exactly if the program is a true stack item and, under the
witness rule, the script has the committed SHA-256, each operand has at most
520 bytes and the multisig answer is true. -/
theorem scriptCheck_witnessMultisig (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : input.scriptSig.code.val = [])
    (pk : coin.output.scriptPubKey.code.val = versionZeroScript program)
    (size : program.length = 32) (supplied : tx.inputWitness i = dummy :: sigs ++ [script])
    (lock : MultisigScript script sigs.length keys) :
    scriptCheck flags coins i tx =
      (castToBool program && (!flags.witness || (decide (Sha256.sha256 script = program) &&
        (dummy :: sigs).all (·.length ≤ 520) &&
        passes (multisigAnswer flags (inputSpend coins i tx) .witnessV0 script dummy sigs
          (keys.map Token.data))))) := by
  rw [scriptCheck_nativeProgram flags ordered selected spent unlock pk (by omega) (by omega),
    supplied, verdict_multisigProgram lock size]

/-- P2SH-wrapped P2WSH multisig adds the redeem script's hash and its
canonical push to the native conditions, with both rules active. -/
theorem scriptCheck_nestedMultisig (flags : Flags)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : DataPushes input.scriptSig.code.val [redeem])
    (pk : coin.output.scriptPubKey.code.val = payToScriptHashScript hash)
    (width : hash.length = 20) (outer : redeem.data = versionZeroScript program)
    (size : program.length = 32) (supplied : tx.inputWitness i = dummy :: sigs ++ [script])
    (lock : MultisigScript script sigs.length keys) (p2sh : flags.p2sh = true)
    (on : flags.witness = true) :
    scriptCheck flags coins i tx =
      (decide (Hash160.hash160 redeem.data = hash) && (castToBool program &&
        (decide (input.scriptSig.code.val = pushEncoding redeem.data) &&
          (decide (Sha256.sha256 script = program) && (dummy :: sigs).all (·.length ≤ 520) &&
            passes (multisigAnswer flags (inputSpend coins i tx) .witnessV0 script dummy sigs
              (keys.map Token.data)))))) := by
  rw [scriptCheck_nestedProgram flags ordered selected spent unlock pk width outer (by omega)
    (by omega), supplied, verdict_multisigProgram lock size, p2sh, on]
  rfl

end BtcLean.Impl.ISA.Spend
