import RattleClassifiedLink

/-!
  # Relating the physical conversion request to the first failed check

  The failed branch is proved with a temporary stop at the conversion
  entry. Each instruction still satisfies the original permission set.
  The same processor cycles supply the concrete run and call state.

  Checked claims:
  * The failed request carries exactly the classifier's fault.
  * Success retains its original checked return and key continuation.
-/

namespace BtcLean.Impl.ISA.X86.Rattle

set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV (Memory DisjointRead)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)
open BtcLean.Impl.ISA.Spend (DerFailure PushSequence)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {m : Memory} {a s t u : State} {flags : BtcLean.Script.Flags} {sig : List UInt8}
  {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}

/-- Every request at an actual conversion endpoint agrees with the
independent classification of the specific measured signature bytes. -/
def FaultIdentified (flags : BtcLean.Script.Flags) (sig : List UInt8) (c : State) : Prop :=
  checkSignatureEncoding flags sig = .error .sigDer →
    ∀ {z fault}, DerBoxCall fault z c → DerFailure.classify sig = some fault

/-- Under the caller's original permissions, the processor reaches
a successful parser return or the first conversion request for the
precise fault selected by the classifier. -/
theorem btcd_classified_request
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    ConcreteSegment permissions u (fun n c =>
      EncodingBoundary m flags i signature key method t u n c ∧
        FaultIdentified flags signature.data c) := by
  by_cases failed : checkSignatureEncoding flags signature.data = .error .sigDer
  case neg =>
    obtain ⟨n, c, trace, boundary, physical⟩ := (btcd_encoding_request entry parser verifier seq).2
    exact ⟨n, c, trace, ⟨boundary, fun fail => (failed fail).elim⟩, physical⟩
  have h := parser_encoding_input entry parser verifier seq
  obtain ⟨user, k, z, _, earlier, count, checked, stop⟩ := h.until.finish
  rcases stop with ⟨ok, _⟩ | ⟨_, site, liveFrame⟩
  · rw [failed] at ok
    contradiction
  have decision : ParserEncoding u flags signature.data method k z := by
    refine ⟨count, until_trace checked, .inr ⟨failed, site, liveFrame⟩, ?_, ?_, ?_⟩
    · intro ok
      rw [failed] at ok
      contradiction
    · rw [liveFrame.1, encoding_link, entry.link]
    simp (disch := decide) only [liveFrame.1, encodingWrites, DisjointRead.read_field]
    exact entry.state.saved.1
  obtain ⟨fault, error⟩ := decision.errorEntry failed
  have box := signature_box (r := z.regs) (f := z.flags) (fs := z.fsBase)
    (sp := derSlot) fault (Eval.preserve checked h.mapped h.until.ex) h.until.ex
    (writable (by decide) (by decide)) (by decide) error.stack.1
  rw [← error.pc] at box
  obtain ⟨_, j, c, steps, later, cycles, pc, stack, bp, g, fs, lo, hi, desc, obj, mem⟩ := box
  have call : DerBoxCall fault z c :=
    ⟨until_trace steps, pc, stack, ⟨bp, g, fs, lo, hi⟩, desc, obj, mem⟩
  have boundary : EncodingBoundary m flags i signature key method t u (k + j) c :=
    ⟨k, z, decision, .inr ⟨failed, by rw [cycles], fault, error, call⟩⟩
  have identified : FaultIdentified flags signature.data c :=
    fun bad _ _ request =>
      first_call_fault h entry.sigBytes.2.2.2.2 bad (checked.trans steps) request
  refine ⟨k + j, c, until_trace (checked.trans steps), ⟨boundary, identified⟩, ?_⟩
  intro d bias dial page initial
  have fresh := realizes_entry (tls := false) { u with flags := .unknown } bias initial
    rfl user (by intro impossible; contradiction)
  have actual := (earlier.append later) dial page fresh
  exact ⟨actual, actual.result⟩

#assert_axioms btcd_classified_request

end BtcLean.Impl.ISA.X86.Rattle
