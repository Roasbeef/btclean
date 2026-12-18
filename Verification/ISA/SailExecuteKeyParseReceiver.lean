import SailExecuteKeyOperandThrough
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParser

/-!
  # The paired legacy receiver

  Use the constructor image on the paired invocation for the
  original scripts, index and caches. The engine argument then
  identifies the live transaction and its active script.

  Checked claims:
  * The paired operands satisfy the ordinary receiver predicate
      on their original transaction and handler caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (verifierMemory VerifierReceiver)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {a t : State}

/-- The paired verifier call has the complete receiver, including
both scripts and the selected input at the actual engine pointer. -/
theorem OperandPath.receiver (path : OperandPath tx i input h signature key a t)
    (size : h.length = 20) :
    VerifierReceiver (verifierMemory tx.body i input input.scriptSig.code.val h)
      tx.body i input.scriptSig.code.val h signature key a t := by
  obtain ⟨scripts, first, second, sep⟩ := path.fixed.scripts size
  refine ⟨path.context, path.fixed, ?_, ?_, ?_, ?_, ?_, first, second, ?_⟩
  all_goals rw [path.context.call.engine]
  · exact path.body
  · exact path.fixed.transaction.1
  · exact path.active
  · exact sep
  · exact scripts
  · exact path.fixed.caches

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.OperandPath.receiver

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
