import SailExecuteKeyBuildPayload
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierConstructed

/-!
  # The handler's measured verifier at the return site

  Success is a complete parse. A successful parse alone says
  nothing about the result of the signature check.

  Checked claims:
  * The linked return retains the caller links, selected
      transaction and all four slices or the zeroed output.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Spend (PushSequence keyParses signatureParses)
open EngineWitness.KeyHash (checkSigSP verifierSP)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out v w y b d : State} {method : UInt8}

/-- The handler recovers the original verifier fields on success.
Failure returns the concrete error, clears the whole object and
precludes ECDSA acceptance on every digest. -/
structure BuildView (d : State) (body : TxBody) (i : Nat) (h : List UInt8)
    (signature key : Script.Token) (method : UInt8) : Prop where
  /-- The handler resumes at its measured constructor link. -/
  pc : d.pc = btcdRV64OpcodeCheckSigBase + 1728
  /-- Its stack is restored. -/
  stack : d.regs 2 = checkSigSP
  /-- Both saved return addresses remain readable. -/
  links : readLE d.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728 ∧
    readLE d.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760
  /-- The original transaction and selected input remain in memory. -/
  transaction : Spend.TxFixture.BodyAt d.mem (EngineWitness.window 0 + 8) i body
  /-- The method is the exact last byte of the original signature. -/
  last : signature.data.getLast? = some method
  /-- Both independent parser results determine the error tag. -/
  accepted : d.regs 10 = 0 ↔
    keyParses key.data = true ∧ signatureParses signature.data.dropLast = true
  /-- The nil pair accompanies the original four measured slices. -/
  live : d.regs 10 = 0 → d.regs 11 = 0 ∧ LiveVerifier d h signature key method
  /-- The error pair accompanies a cleared object and implies rejection. -/
  failed : d.regs 10 ≠ 0 →
    d.regs 10 = btcdRV64ErrorStringITabBase ∧ d.regs 11 = btcdRV64ECDSAParseErrorBase ∧
    (∀ j, j < 36 → readLE d.mem (checkSigSP + 8 + word (8 * j)) 8 = 0) ∧
    ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false

/-- Both returns to the original opcode retain the transaction,
saved links and exact verifier or failure data. -/
theorem BuildPath.read (built : BuildPath t w y b d)
    (ret : ParserReturn t v w method signature key)
    (path : ParsePath tx i input h signature key a s t u out method)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    BuildView d tx.body i h signature key method := by
  have entry := path.entry.encoding.parser
  have slices := built.payload ret entry size
  obtain ⟨choice, _, back, _, output, _⟩ := built
  have accepted := output.accepted back ret.1
  refine ⟨output.2.1, output.2.2.2.1, output.links back choice, ?_, path.entry.encoding.last,
    accepted, ?_, ?_⟩
  · have body := output.transaction back choice ret.1 entry bounds selected rfl unlock size
    rwa [entry.engine] at body
  · intro ok
    have tag := ret.1.accepted.mpr (accepted.mp ok)
    refine ⟨?_, slices ok⟩
    rw [output.2.2.2.2.2.2, back.2.2.2.2.2.2.2, decide_eq_true tag]
    rfl
  intro err
  obtain ⟨tag, obj, reject⟩ := output.rejected back ret.1 err
  exact ⟨tag, obj, output.empty err, reject⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.BuildPath.read

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
