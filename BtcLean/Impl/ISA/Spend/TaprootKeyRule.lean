import BtcLean.Script.Spend.AnnexSpend
import BtcLean.Script.Spend.Properties

/-!
  # The Script rule for a Taproot key spend

  Checked claims:
  * For the locking script OP_1 and a key of 32 bytes that is true as a stack
    element, an empty unlocking script, and a witness of one signature and at
    most one annex, scriptCheck accepts exactly if checkSchnorrSignature
    accepts the signature under the key.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script
open BtcLean.Script.Taproot (annex?)

/-- The witness of a key spend holds the signature and at most one annex. -/
def KeyWitness (witness : List (List UInt8)) (sig : List UInt8) : Prop :=
  witness = [sig] ∨ ∃ a, witness = [sig, a] ∧ annex? witness = some a

/-- scriptCheck accepts the spend exactly if the signature is valid. -/
theorem scriptCheck_taprootKey {flags : Flags} {coins : List Coin} {tx : Tx} {i : Nat}
    {input : TxIn} {coin : Coin} {witness : List (List UInt8)} {key sig : List UInt8}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = [])
    (right : coin.output.scriptPubKey.code.val = 0x51 :: 0x20 :: key)
    (held : tx.inputWitness i = witness) (shape : KeyWitness witness sig)
    (segwit : flags.witness = true) (taproot : flags.taproot = true)
    (size : key.length = 32) (yes : castToBool key = true) :
    scriptCheck flags coins i tx = true ↔
      SpendContext.checkSchnorrSignature ⟨coins.map Coin.output, i, tx⟩ (annex? witness) none sig
        key = .ok () := by
  rw [scriptCheck_eq flags ordered selected spent, left, right, held,
    verifyScript_eq_verifyTaproot segwit taproot _ size yes]
  have strip : (Taproot.stripAnnex witness).reverse = [sig] := by
    rcases shape with rfl | ⟨a, rfl, some_⟩
    · rw [Taproot.stripAnnex_of_annex?_eq_none
        (Taproot.annex?_eq_none_of_length_lt_two (by simp))]
      rfl
    · rw [Taproot.stripAnnex_of_annex?_eq_some some_]
      rfl
  simp only [verifyTaproot, strip]
  cases SpendContext.checkSchnorrSignature ⟨coins.map Coin.output, i, tx⟩ (annex? witness) none sig
    key <;> simp [spendVerdict]

end BtcLean.Impl.ISA.Spend
