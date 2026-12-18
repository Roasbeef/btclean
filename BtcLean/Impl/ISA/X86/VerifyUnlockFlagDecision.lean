import BtcLean.Impl.ISA.X86.VerifyUnlockFlagStrict
import BtcLean.Impl.ISA.Spend.KeyHashEncodingError

/-!
  # The flag-dependent encoding result

  Both outcomes refer to the same encoding CALL. The enabled
  branch uses the checked nested return and the disabled branch
  never runs the predicate.

  Checked claims:
  * The reached return block matches the independent signature encoding test.
  * A failed check writes SCRIPT_ERR_SIG_DER to the actual status address.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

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

/-- The independent BIP66 decision on a nonempty stack item. -/
def encodingAccepted (flags : Script.Flags) (signature : List UInt8) : Bool :=
  !(flags.derSig && !Der.isStrict signature.dropLast)

/-- The independent encoding test returns success or precisely
the DER error on the first owned stack item. -/
theorem EncodingInput.agrees (h : EncodingInput flags signature key array ptr address s) :
    Script.Interpreter.checkSignatureEncoding flags signature =
      if encodingAccepted flags signature then .ok () else .error .sigDer := by
  rw [Spend.keyHash_encoding flags h.bytes.1, encodingAccepted]
  cases flags.derSig <;> cases Der.isStrict signature.dropLast <;> rfl

/-- The reached return block, including the checked nested test
when enabled and the actual status write when rejected. -/
structure EncodingDecision (flags : Script.Flags) (signature : List UInt8)
    (t u : State) : Prop where
  /-- The return block follows the flag test in this invocation. -/
  trace : CheckedTrace permissions t u
  /-- DERSIG enabled implies the actual call and predicate return. -/
  nested : flags.derSig = true → ∃ v, EncodingNested flags signature t v ∧
    CheckedTrace permissions v u
  /-- Success enters the block setting EAX. Failure enters directly after it. -/
  pc : u.pc = coreAMD64CheckSignatureEncodingBase +
    (if encodingAccepted flags signature then 106 else 111)
  /-- The call frame and thread still belong to the original invocation. -/
  frame : u.regs 4 = findSP + 96 ∧ u.fsBase = 0x6000
  /-- The only new writes are nested scratch and, upon failure, the error. -/
  reads : ∀ a n, DisjointRead findSP 96 a n →
    (encodingAccepted flags signature = false → DisjointRead (registers 9) 4 a n) →
    readLE u.mem a n = readLE t.mem a n
  /-- A rejected signature gives both the failure byte and the DER status. -/
  error : encodingAccepted flags signature = false →
    u.regs 0 = 0 ∧ readLE u.mem (registers 9) 4 = 23

/-- The nested return has a finite checked trace from the original call site. -/
theorem EncodingNested.trace (h : EncodingNested flags signature t u) :
    CheckedTrace permissions t u := by
  obtain ⟨_, call, _, _, _, _, _, run, _, ret, rfl⟩ := h.path
  exact call.trans (run.tail ret)

/-- Core reaches the success block when the test is disabled or
passes. Otherwise it records the error before checking the guard. -/
theorem EncodingGate.decide
    (g : EncodingGate flags signature ptr array s entry t)
    (h : EncodingInput flags signature key array ptr address s) :
    ∃ u, EncodingDecision flags signature t u := by
  cases yes : flags.derSig
  · have ok : encodingAccepted flags signature = true := by simp [encodingAccepted, yes]
    exact ⟨t, .refl, by simp [yes], by rw [ok, g.pc, yes]; rfl,
      g.frame, fun _ _ _ _ => rfl, by simp [ok]⟩
  obtain ⟨v, test⟩ := g.strictReturn h yes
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
