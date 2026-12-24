import BtcLean.Impl.ISA.X86.VerifyItemEncodingStrict
import BtcLean.Impl.ISA.Spend.KeyHashEncodingError
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagDecision

/-!
  # The flag-dependent encoding result with optional payloads

  Either operand may be empty. An empty operand occupies its slot with
  a null pointer and owns no allocation.

  Checked claims:
  * The reached return block matches the independent signature encoding test.
  * A failed check writes SCRIPT_ERR_SIG_DER to the actual status address.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

/-- The independent encoding test returns success or precisely
the DER error on the first owned stack item. -/
theorem encodingVerdict (nonempty : signature ≠ []) :
    Script.Interpreter.checkSignatureEncoding flags signature =
      if encodingAccepted flags signature then .ok () else .error .sigDer := by
  rw [Spend.keyHash_encoding flags nonempty, encodingAccepted]
  cases flags.derSig <;> cases Der.isStrict signature.dropLast <;> rfl

/-- Core reaches the success block when the test is disabled or
passes. Otherwise it records the error before checking the guard. -/
theorem EncodingGate.itemDecide
    (g : EncodingGate flags signature ptr array s entry t)
    (h : ItemEncodingInput flags signature key array ptr address s) (nonempty : signature ≠ []) :
    ∃ u, EncodingDecision flags signature t u := by
  cases yes : flags.derSig
  · have ok : encodingAccepted flags signature = true := by simp [encodingAccepted, yes]
    exact ⟨t, .refl, by simp [yes], by rw [ok, g.pc, yes]; rfl,
      g.frame, fun _ _ _ _ => rfl, by simp [ok]⟩
  obtain ⟨v, test⟩ := EncodingGate.itemStrict g h nonempty yes
  have ex := executable (a := coreAMD64CheckSignatureEncodingBase)
    (n := coreAMD64CheckSignatureEncoding.size) (by decide) (by decide +kernel)
  have code := Eval.preserve (g.call.trace.trans (g.trace.trans test.trace)) h.helper ex
  have bit := test.bit
  cases hit : Der.isStrict signature.dropLast
  · have bad : encodingAccepted flags signature = false := by simp [encodingAccepted, yes, hit]
    obtain ⟨_, u, path, pc, fs, mem, rsp, zero⟩ :=
      Eval.Consensus.strictFail (f := v.flags) (fs := v.fsBase) code ex test.frame.1
        test.inputs.2 (by simpa [hit] using bit) (by decide) (writable (by decide) (by decide))
    rw [← test.pc] at path
    refine ⟨u, test.trace.trans path, fun _ => ⟨v, test, path⟩, by rw [bad]; exact pc,
      ⟨rsp, fs.trans test.frame.2⟩, ?_, fun _ => ⟨zero, ?_⟩⟩
    · intro a n low sep
      rw [mem, (sep bad).read_store, test.reads a n low]
    rw [mem]
    rw [← Next.readFour, Btcd.RiscV.readLE_store32]
    rfl
  have ok : encodingAccepted flags signature = true := by simp [encodingAccepted, yes, hit]
  obtain ⟨_, u, path, pc, fs, mem, rsp⟩ :=
    Eval.Consensus.strictPass (f := v.flags) (fs := v.fsBase) code ex test.frame.1
      test.inputs.1 (by simpa [hit] using bit)
  rw [← test.pc] at path
  exact ⟨u, test.trace.trans path, fun _ => ⟨v, test, path⟩, by rw [ok]; exact pc,
    ⟨rsp, fs.trans test.frame.2⟩, fun a n low _ => by rw [mem, test.reads a n low],
    by simp [ok]⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
