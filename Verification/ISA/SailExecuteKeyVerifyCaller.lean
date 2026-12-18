import SailExecuteKeyVerifyOutcome

/-!
  # The original locking script caller after comparison

  Recover the execution images and parser from the constructor
  in the selected paired path. Use the same restricted policy
  for the dispatcher, method, loop and wrapper.

  Checked claims:
  * The original input supplies all four caller images.
  * Linked returns share both endpoints with the checked paths.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (permissions)
open PushFixture (ram ordinary)
open Spend (PushSequence)
open EngineWitness.KeyHash (verifierMemory verifierInstalled)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {coins : List Coin} {coin : Coin} {P : State → State → State → State → Prop} {s t : State}

/-- The actual selected SHA caller supplies the original code,
parser and stack access for the remaining interpreter steps. -/
theorem ThroughBoolean.locking (run : ThroughBoolean tx coins i input coin h signature key P)
    (bounds : Spend.TxLimits tx.body)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    Locking (verifierMemory tx.body i input input.scriptSig.code.val h)
      i input.scriptSig.code.val h := by
  obtain ⟨_, ⟨_, ⟨_, _, selected, _⟩, _⟩, _⟩ := run
  have valid := (List.getElem?_eq_some_iff.mp selected.inputAt).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, _⟩ := verifierInstalled valid fit unlock size input
  exact selected.paired.locking valid fit unlock size ok

/-- Each linked interpreter epilogue returns to the same caller
in the paired path and in the ordinary checked trace. -/
theorem lockingReturn (loaded : Loaded ram DupImages s.mem)
    (run : Returns policy s (· = t)) :
    Returns permissions s (· = t) ∧ PairedReturnIn ram DupImages s (· = t) := by
  refine ⟨?_, paired_end ordinary dup_gap loaded run⟩
  obtain ⟨before, after, path, ret, last, same⟩ := run
  exact ⟨before, after, path.mono allowed, ret, liftStep allowed last, same⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ThroughBoolean.locking
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.lockingReturn

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
