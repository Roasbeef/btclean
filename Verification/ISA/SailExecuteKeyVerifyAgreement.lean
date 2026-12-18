import SailExecuteKeyVerifyReadback
import BtcLean.Impl.ISA.Spend.KeyHashMismatchRV64

/-!
  # Agreement of the two checked RV64 rejection callers

  The earlier caller installs the selected script slices. The paired
  caller also installs the transaction. Compare the actual returned
  registers and error object from each execution.

  Checked claims:
  * The paired and prior callers agree on all public error fields.
  * Both have concrete witnesses for a mismatching commitment and
    agree with the independent Script verdict under clear flags.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open Spend.KeyHashFixture (RVRejects RVMismatchExit rvReject_of_weight)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {first second third left right : Memory}
  {final stock : State} {verdict : Bool}

/-- A stock checked return exposes the same caller fields as
the paired client with a complete transaction in memory. -/
theorem stockErrorView {sig : List UInt8} {count : Nat}
    (run : RVMismatchExit i count sig h signature key verdict stock) :
    ErrorView stock verdict := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, exit, nil⟩ := run
  exact errorView exit nil

/-- Every connected paired rejection and every stock checked
rejection for this input give equal public observations. -/
theorem RejectionRun.agree (run : RejectionRun tx coins i input coin h signature key
    first second third left right verdict final)
    (oldPath : RVMismatchExit i tx.body.inputs.val.length input.scriptSig.code.val h
      signature key verdict stock) :
    errorObservation final = errorObservation stock :=
  run.view.agree (stockErrorView oldPath)

/-- Both callers have checked returns, and every assignment of
paired scratch values gives a concrete result that agrees with
every stock return at the public interface. -/
def RejectionAgreement (tx : Tx) (coins : List Coin) (i : Nat) (input : TxIn) (coin : Coin)
    (h : List UInt8) (signature key : Script.Token) (verdict : Bool) : Prop :=
  let sig := input.scriptSig.code.val
  let count := tx.body.inputs.val.length
  RVRejects i count sig h signature key verdict ∧
    Rejects tx coins i input coin h signature key verdict ∧
    (∃ stock, RVMismatchExit i count sig h signature key verdict stock) ∧
    ∀ first second third left right, ∃ final,
      RejectionRun tx coins i input coin h signature key
        first second third left right verdict final ∧
      final.pc = 0x5000 ∧ (final.regs 10 == 0) = verdict ∧
      ∀ stock, RVMismatchExit i count sig h signature key verdict stock →
        errorObservation final = errorObservation stock

/-- The linked paired result, the existing checked rejection and
the independent clear-flags Script test agree for every mismatching
key on the selected two-push input. -/
theorem rejectionAgreement_of_weight {block : BtcLean.Block}
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript h)
    (size : h.length = 20) (different : Hash160.hash160 key.data ≠ h) :
    Script.scriptCheck .none coins i tx = false ∧
      RejectionAgreement tx coins i input coin h signature key
        (Script.scriptCheck .none coins i tx) := by
  obtain ⟨verdict, paired⟩ := reject_of_weight weight member ordered selected spent unlock
    pk size different
  obtain ⟨_, checked⟩ := rvReject_of_weight weight member ordered selected spent unlock pk size
    different
  obtain ⟨stock, actual, _⟩ := checked.witness
  refine ⟨verdict, checked, paired, ⟨stock, actual⟩, ?_⟩
  intro first second third left right
  obtain ⟨final, path, pc, nil⟩ := paired.witness first second third left right
  exact ⟨final, path, pc, nil, fun _ oldPath => path.agree oldPath⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.stockErrorView
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RejectionRun.agree
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.rejectionAgreement_of_weight

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
