import BtcLean.Impl.ISA.Spend.LegacyRules

/-!
  # Spends before Taproot

  The theorems on VerifyScript for both architectures cover the same inputs.
  Only a native version 1 program of 32 bytes follows the Taproot rules, and
  only under the TAPROOT flag.

  Checked claims:
  * `EarlySpend.valid`: every spend that the reference accepts satisfies the
    condition of the theorems if it does not follow the Taproot rules and its
    witness has at most 1001 items.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (SpendContext scriptCheck verifyScript verifyWitnessProgram)

/-- If the verdict is the one of a version 0 program of 32 bytes, the proof
covers the witness: it has at most 1001 items. -/
def WitnessReach (flags : Script.Flags) (ctx : SpendContext) (sig lock : List UInt8)
    (witness : List (List UInt8)) : Prop :=
  ∀ program wrapped, program.length = 32 → verifyScript flags ctx sig lock witness =
    verifyWitnessProgram flags ctx witness 0 program wrapped → witness.length ≤ 1001

/-- A spend of this locking script follows the Taproot rules: the script is a
version 1 program of 32 bytes. -/
def TaprootLock (flags : Script.Flags) (lock : List UInt8) : Prop :=
  flags.taproot = true ∧ ∃ program : List UInt8, program.length = 32 ∧
    Script.witnessProgram? lock = some (1, program)

/-- The input is a spend before Taproot that the machine theorems cover. -/
structure EarlySpend (flags : Script.Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop where
  /-- Bitcoin Core allows the witness flag only together with the P2SH flag. -/
  needs : flags.witness = true → flags.p2sh = true
  /-- The Taproot rules do not apply. -/
  early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val
  /-- A P2WSH witness has at most 1001 items. -/
  reach : WitnessReach flags (inputSpend coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i)
  /-- No script reads an invalid number. -/
  numbers : verifyScript flags (inputSpend coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) ≠ .error (.script .invalidNumber)

variable {flags : Script.Flags} {coins : List Coin} {i : Nat} {tx : Tx} {input : TxIn}
  {coin : Coin}

/-- The reference has no error for a valid spend. -/
theorem verifyScript_valid (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (valid : scriptCheck flags coins i tx = true) :
    verifyScript flags (inputSpend coins i tx) input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i) = .ok () := by
  rw [Script.scriptCheck_eq flags ordered selected spent] at valid
  revert valid
  cases verifyScript flags (inputSpend coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) with
  | ok => exact fun _ => rfl
  | error e => exact fun bad => by cases bad

/-- A valid spend is covered. -/
theorem EarlySpend.valid (needs : flags.witness = true → flags.p2sh = true)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val)
    (few : (tx.inputWitness i).length ≤ 1001)
    (fine : verifyScript flags (inputSpend coins i tx) input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i) = .ok ()) :
    EarlySpend flags coins i tx input coin :=
  ⟨needs, early, fun _ _ _ _ => few, by rw [fine]; exact fun bad => by cases bad⟩

end BtcLean.Impl.ISA.Spend
