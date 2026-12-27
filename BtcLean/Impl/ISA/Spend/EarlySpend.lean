import BtcLean.Script.Spend.CachedSpend

/-!
  # Spends before Taproot

  The theorems on VerifyScript for both architectures cover the same inputs.
  Only a native version 1 program of 32 bytes follows the Taproot rules, and
  only under the TAPROOT flag.

  Checked claims:
  * `EarlySpend.valid`: every spend that the reference accepts satisfies the
    condition of the theorems if it does not follow the Taproot rules.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (SpendChecker cachedCheck inputCheck verifyScriptBy)

/-- A spend of this locking script follows the Taproot rules: the script is a
version 1 program of 32 bytes. -/
def TaprootLock (flags : Script.Flags) (lock : List UInt8) : Prop :=
  flags.taproot = true ∧ ∃ program : List UInt8, program.length = 32 ∧
    Script.witnessProgram? lock = some (1, program)

/-- VerifyScript runs a witness program of version 0. The program is the
locking script or the redeem script of a script hash. -/
def RunsZero (flags : Script.Flags) (sc : SpendChecker) (sig lock : List UInt8) : Prop :=
  flags.witness = true ∧ ∃ program, Script.witnessProgram? lock = some (0, program) ∨
    Script.isPayToScriptHash lock = true ∧ ∃ redeem rest,
      Script.verifyLegacyStacks flags (sc.signatureChecker none none) sig lock =
        .ok (redeem :: rest) ∧ Script.witnessProgram? redeem = some (0, program)

/-- The input is a spend before Taproot that the machine theorems cover. -/
structure EarlySpend (seen : Option Script.SignatureCache) (flags : Script.Flags)
  (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop where
  /-- Bitcoin Core allows the witness flag only together with the P2SH flag. -/
  needs : flags.witness = true → flags.p2sh = true
  /-- The Taproot rules do not apply. -/
  early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val
  /-- No script reads an invalid number. -/
  numbers : verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) ≠ .error (.script .invalidNumber)

variable {seen : Option Script.SignatureCache} {flags : Script.Flags} {coins : List Coin} {i : Nat}
  {tx : Tx} {input : TxIn}
  {coin : Coin}

/-- The reference has no error for a valid spend. -/
theorem verifyScript_valid (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (valid : cachedCheck seen flags coins i tx = true) :
    verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i) = .ok () := by
  rw [Script.cachedCheck_eq ordered selected spent] at valid
  revert valid
  cases verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) with
  | ok => exact fun _ => rfl
  | error e => exact fun bad => by cases bad

/-- A valid spend is covered. -/
theorem EarlySpend.valid (needs : flags.witness = true → flags.p2sh = true)
    (early : flags.witness = true → ¬TaprootLock flags coin.output.scriptPubKey.code.val)
    (fine : verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
      coin.output.scriptPubKey.code.val (tx.inputWitness i) = .ok ()) :
    EarlySpend seen flags coins i tx input coin :=
  ⟨needs, early, by rw [fine]; exact fun bad => by cases bad⟩

end BtcLean.Impl.ISA.Spend
