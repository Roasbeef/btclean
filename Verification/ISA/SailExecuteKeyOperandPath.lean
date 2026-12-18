import SailExecuteKeyOperandCall
import BtcLean.Impl.ISA.RV64.EngineWitnessLockedVerifier

/-!
  # The paired transfer from CHECKSIG to the legacy verifier

  Retain the two helper returns as distinct boundaries. The
  resulting key and signature slices come from the original
  spend, whose transaction and caller fields remain intact.

  Checked claims:
  * At the actual verifier entry the paired pops and the ordinary
    client refer to the same selected transaction.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open Spend (PushSequence)
open EngineWitness.KeyHash (FromConstructor verifierMemory verifierInstalled transactionKept
  CheckSigPopped KeyRemoved VerifierContext)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {result a : State}

/-- A paired verifier invocation retains each pop, both transaction
views and the actual legacy arguments. -/
structure OperandPath (tx : Tx) (i : Nat) (input : TxIn) (h : List UInt8)
    (signature key : Script.Token) (a t : State) : Prop where
  /-- The second pop starts at the very first return. -/
  pops :
    let sig := input.scriptSig.code.val
    ∃ b s, KeyRemoved sig signature key a b ∧
      OperandCall (btcdRV64OpcodeCheckSigBase + 72) a b ∧
      CheckSigPopped sig signature key a s ∧
      OperandCall (btcdRV64OpcodeCheckSigBase + 94) b s ∧
      readLE s.mem (EngineWitness.window 0 + 296) 8 = 0 ∧
      Relation.ReflTransGen (PairedIn ram OperandImages) s t
  /-- The ordinary verifier context holds on the paired state. -/
  context : VerifierContext tx.body i input.scriptSig.code.val h signature key a t
  /-- The verified caller retains its original scripts and engine. -/
  fixed : FromConstructor (verifierMemory tx.body i input input.scriptSig.code.val h)
    i input.scriptSig.code.val h t.mem
  /-- The locking script remains active. -/
  active : readLE t.mem (EngineWitness.window 0 + 152) 8 = 1
  /-- The engine refers to the actual selected transaction. -/
  body : Spend.TxFixture.BodyAt t.mem (EngineWitness.window 0 + 8) i tx.body

/-- At this handler both actual stack removals and the legacy
verifier call preserve the selected transaction. -/
theorem CheckPath.operands (path : CheckPath tx i input h signature key result a)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    ∃ t, OperandPath tx i input h signature key a t := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  obtain ⟨ok, images⟩ := verifierInstalled valid fit unlock size input
  obtain ⟨z, _, _, _, _, call⟩ := path.call
  obtain ⟨b, keyPop, keyPath⟩ := popKey call path.code
  obtain ⟨s, pops, sigPath⟩ := popSignature keyPop keyPath call path.code
  have loaded := ((operandLoaded path.code).after keyPath.1).after sigPath.1
  obtain ⟨t, invoke, paired⟩ := invokeBase pops call loaded unlock
  have context := invoke.context call path.code bounds selected rfl unlock size ok images
  obtain ⟨fixed, active⟩ := invoke.fixed call path.caller.fixed
  have body := fixed.moved context.transaction (transactionKept (invoke.kept call))
  exact ⟨t, ⟨b, s, keyPop, keyPath, pops, sigPath, (pops.main call).2.1, paired⟩,
    context, fixed, active, body⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.CheckPath.operands

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
