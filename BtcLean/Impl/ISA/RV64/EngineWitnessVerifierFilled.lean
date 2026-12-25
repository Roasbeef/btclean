import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierEmpty

/-!
  # The selected RV64 base verifier in the caller's memory

  Checked claims:
  * With a nil parse error the linked constructor tags the result
    and copies all fourteen words from the local record.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {b c d : State}

/-- The constructor sets the base-verifier tag on success. -/
def verifierTagged (b : State) : Memory :=
  storeLE 1 (verifierEmpty b) (verifierSP + 296) 1

/-- The caller receives the local record only if the parser succeeded. -/
def verifierResult (b : State) : Memory :=
  if b.regs 22 = 0 then
    copyVerifier (verifierTagged b) (verifierSP + 64) (verifierSP + 304) 14
  else verifierEmpty b

/-- Setting the first byte leaves every read outside the caller
output, including the entire local copy, untouched. -/
theorem verifierTagged_framed (b : State) :
    Framed (verifierLocal b) (verifierTagged b) (verifierSP + 296) 288 := by
  intro x n gap
  have away : DisjointRead (verifierSP + 296) 1 x n := gap.storeField 0 1 (by decide)
  exact (away.read_store _ _).trans (verifierEmpty_framed b x n gap)

/-- Only the caller's 288 bytes can change after the two local copies. -/
theorem verifierResult_framed (b : State) :
    Framed (verifierLocal b) (verifierResult b) (verifierSP + 296) 288 := by
  unfold verifierResult
  split
  · intro x n gap
    exact (copyVerifier_framed _ _ _ 14 (by decide) _ _
      (gap.storeField 8 112 (by decide))).trans (verifierTagged_framed _ _ _ gap)
  exact verifierEmpty_framed _

/-- The constructor's original image stays mapped across both local
copies and every prefix confined to the caller output. -/
theorem ConstructorCode.result (code : ConstructorCode b.mem)
    (frame : Framed (verifierLocal b) m (verifierSP + 296) 288) :
    ConstructorCode m := by
  have image := (verifierLocal_framed b).mapped (code.safe.storeField 64 224 (by decide)) code.1
  exact ⟨frame.mapped (code.safe.storeField 296 288 (by decide)) image, code.2⟩

/-- With a nil error, the linked instructions supply the base tag and
copy every local field into the opcode's result. -/
theorem Emptied.publish (blank : Emptied b c) (code : ConstructorCode b.mem)
    (ok : b.regs 22 = 0) :
    CheckedArrives permissions c (fun d =>
      d.pc = btcdRV64NewBaseSigVerifierBase + 548 ∧ d.mem = verifierResult b ∧
      d.regs 2 = verifierSP ∧ d.regs 27 = b.regs 27) := by
  have image := (code.result (verifierEmpty_framed b)).1
  rw [← blank.mem] at image
  have write : Span permissions.writable verifierSP 584 := writable (by decide) (by decide)
  obtain ⟨v, start, atCopy, mem, stack, g, src, dst⟩ :=
    verifierTag (w := false) image code.2.1 code.safe write (by decide) blank.stack.1
      (blank.src ok)
  dsimp only [makerBase] at start atCopy
  have enter := blank.pc
  rw [ite_eq_left ok] at enter
  rw [← enter] at start
  rw [blank.mem] at mem
  have mapped := (code.result (verifierTagged_framed b)).1
  change v.mem = verifierTagged b at mem
  rw [← mem] at mapped
  obtain ⟨d, trace, here, copied, sp, tls, _⟩ := verifierPublish (w := false) mapped code.2.1
    code.safe write (by decide) stack (readable (by decide)) src dst
  dsimp only [makerBase] at trace
  rw [← atCopy] at trace
  rw [mem] at copied
  refine ⟨d, start.trans trace, here, ?_, sp, tls.trans (g.trans blank.stack.2)⟩
  rw [verifierResult, ite_eq_left ok, copied]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
