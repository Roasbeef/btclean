import BtcLean.Script.Spend.CachedSpend

/-!
  # Legacy spends

  The theorems on VerifyScript for both architectures cover the same inputs.

  Checked claims:
  * This module states a condition. It has no theorem.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script (inputCheck verifyScriptBy)

/-- The input is a legacy spend that the machine theorems cover. -/
structure LegacySpend (seen : Option Script.SignatureCache) (flags : Script.Flags)
  (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) : Prop where
  /-- Bitcoin Core allows the witness flag only together with the P2SH flag. -/
  needs : flags.witness = true → flags.p2sh = true
  /-- The locking script is not a witness program. -/
  plain : flags.witness = true →
    Script.witnessProgram? coin.output.scriptPubKey.code.val = none
  /-- The redeem script of a P2SH spend is not a witness program. -/
  inner : flags.witness = true →
    Script.isPayToScriptHash coin.output.scriptPubKey.code.val = true →
    ∀ code rest, Script.verifyLegacyStacks flags
        ((inputCheck seen coins i tx).spendChecker.signatureChecker none none)
          input.scriptSig.code.val
        coin.output.scriptPubKey.code.val = .ok (code :: rest) →
      Script.witnessProgram? code = none
  /-- No script reads an invalid number. -/
  numbers : verifyScriptBy flags (inputCheck seen coins i tx) input.scriptSig.code.val
    coin.output.scriptPubKey.code.val (tx.inputWitness i) ≠ .error (.script .invalidNumber)

end BtcLean.Impl.ISA.Spend
