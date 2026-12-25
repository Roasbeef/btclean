import BtcLean.Impl.ISA.LoopWitnessRule
import BtcLean.Impl.ISA.Spend.TaprootRules
import BtcLean.Script.Spend.ScriptCheck

/-!
  # The rule for a spend by the key path of Taproot, as the loop sees it

  A Taproot output is OP_1 and a push of 32 bytes. The loop runs this script
  and then the check of the program. If the witness without its annex is one
  item, this check is one signature check.

  Checked claims:
  * The output script leaves the program on top of the stack.
  * With both rules active the spend passes exactly if the program is a true
    item and Script accepts the signature under it.
  * Such a witness has one item, or it has two and the last one is an annex.
  * The consensus rule for one input is this rule for the coin that it spends.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Script
open BtcLean.Impl.ISA.Spend (eval_versionOne verifyTaproot_keyPath versionOneScript
  witnessProgram_versionOne)

variable {flags : Flags} {spend : SpendContext} {key sig text : List UInt8}
  {witness : List (List UInt8)}

/-- The output script is short. -/
theorem key_length (size : key.length = 32) : (versionOneScript key).length = 34 := by
  simp [versionOneScript, pushEncoding, size]

/-- The output script leaves the program above the version. -/
theorem evalList_key (size : key.length = 32) : ∃ rest,
    evalList ⟨flags, .base, spend.signatureChecker none none, text⟩ [versionOneScript key] [] =
      .ok (key :: rest) := by
  obtain ⟨rest, run⟩ := eval_versionOne flags (spend.signatureChecker none none) size
  exact ⟨rest, by rw [evalList_eval (by rw [key_length size]; decide)]; exact run⟩

/-- The rule for a Taproot output is the rule for the witness under a true output key. -/
theorem tap_rule (size : key.length = 32) (native : flags.witness = true)
    (active : flags.taproot = true) :
    verifyScript flags spend [] (versionOneScript key) witness = .ok () ↔
      castToBool key = true ∧ verifyTaproot flags spend witness key = .ok () := by
  obtain ⟨_, run⟩ := eval_versionOne flags (spend.signatureChecker none none) size
  rw [Spend.verifyScript_nativeProgram (witnessProgram_versionOne size) run, ite_eq_left native]
  cases castToBool key
  · simp
  · simp [verifyWitnessProgram, size, active]

/-- The rule for a Taproot output and a witness for the key path. -/
theorem key_rule (size : key.length = 32) (shape : Taproot.stripAnnex witness = [sig])
    (native : flags.witness = true) (active : flags.taproot = true) :
    verifyScript flags spend [] (versionOneScript key) witness = .ok () ↔
      castToBool key = true ∧
        spend.checkSchnorrSignature (Taproot.annex? witness) none sig key = .ok () := by
  rw [tap_rule size native active, verifyTaproot_keyPath shape]

/-- The number of items of a witness for the key path. -/
theorem key_items (shape : Taproot.stripAnnex witness = [sig]) :
    witness.length = 1 ∨ witness.length = 2 ∧ ∃ a, Taproot.annex? witness = some a := by
  unfold Taproot.stripAnnex at shape
  cases found : Taproot.annex? witness with
  | none =>
    rw [found, ite_eq_right (by simp)] at shape
    exact .inl (by rw [shape]; rfl)
  | some a =>
    rw [found, ite_eq_left (by simp)] at shape
    have size := congrArg List.length shape
    rw [List.length_dropLast, List.length_singleton] at size
    exact .inr ⟨by omega, a, rfl⟩

/-- The consensus rule accepts the input `i` exactly if `verifyScript` accepts its script and
its witness for the coin that it spends. -/
theorem check_iff_verify {coins : List Coin} {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin) :
    scriptCheck flags coins i tx = true ↔
      verifyScript flags ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
        coin.output.scriptPubKey.code.val (tx.inputWitness i) = .ok () := by
  rw [scriptCheck_eq _ ordered selected spent]
  cases verifyScript flags ⟨coins.map Coin.output, i, tx⟩ input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) with
  | error e => simp [spendVerdict]
  | ok u => simp [spendVerdict]

end BtcLean.Impl.ISA.Loop
