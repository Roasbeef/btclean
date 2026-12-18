import SailExecuteKeyOperandPath

/-!
  # Reading the selected CHECKSIG arguments after both pops

  Observe x10 and x13 in the actual verifier state. Their
  measured lengths come from x11 and x14. The engine pointer
  in x16 supplies the transaction view.

  Checked claims:
  * The constructor receives the key first and the signature second,
    with the same input and both original capacities.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open Spend (PushSequence)
open Tokenizer (sliceCapacity)
open EngineWitness.KeyHash (checkSigSP)

set_option maxRecDepth 65536

variable {i : Nat} {h : List UInt8} {signature key : Script.Token} {tx : Tx} {input : TxIn}
  {a t : State}

/-- The measured key and signature slices and the original engine
at the linked entry to the legacy verifier constructor. -/
def OperandView (t : State) (body : TxBody) (i : Nat) (sig : List UInt8)
    (signature key : Script.Token) : Prop :=
  t.pc = btcdRV64NewBaseSigVerifierBase ∧ t.regs 1 = btcdRV64OpcodeCheckSigBase + 1728 ∧
  t.regs 2 = checkSigSP ∧ t.regs 27 = 0x6000 ∧
  t.regs 12 = sliceCapacity signature.byteSize sig.length key.opcode ∧
  t.regs 15 = sliceCapacity 0 sig.length signature.opcode ∧
  ShaReply.argument t.mem (t.regs 10) (t.regs 11) = key.data ∧
  ShaReply.argument t.mem (t.regs 13) (t.regs 14) = signature.data ∧
  t.regs 16 = EngineWitness.window 0 ∧ readLE t.mem (t.regs 16 + 152) 8 = 1 ∧
  Spend.TxFixture.BodyAt t.mem (t.regs 16 + 8) i body

/-- Both slices at the reached constructor are the original push
payloads, and the engine refers to the selected transaction. -/
theorem OperandPath.reads (path : OperandPath tx i input h signature key a t)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) :
    OperandView t tx.body i input.scriptSig.code.val signature key := by
  have call := path.context.call
  obtain ⟨_, keySize⟩ := unlock.bounds key (by simp)
  obtain ⟨_, sigSize⟩ := unlock.bounds signature (by simp)
  refine ⟨call.pc, call.link, call.stack.1, call.stack.2, call.publicKey.2.2,
    call.signatureWords.2.2, ?_, ?_, call.engine, ?_, ?_⟩
  · exact ShaReply.reads call.publicKey.2.1 (by omega) path.context.publicKey
  · exact ShaReply.reads call.signatureWords.2.1 (by omega) path.context.signature
  · rw [call.engine]
    exact path.active
  rw [call.engine]
  exact path.body

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.OperandPath.reads

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
