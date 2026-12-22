import RattleSignatureBox
import RattleBoxObserved

/-!
  # The parser's decision through the conversion request

  Success reaches the parser with the existing checked continuation
  to public key parsing. On failure the same processor run continues
  into the selected constructor and stops at the runtime's entry.

  Checked claims:
  * The original parser state suffices for both processor dialects.
  * Every physical failure endpoint exposes the complete call frame.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
open BtcLean.Impl.Btcd.RiscV (DisjointRead storeLE)
open BtcLean.Impl.ISA.X86.Execute (encodingWrites)

variable {s t : State} {sp : Word}
variable {flags : BtcLean.Script.Flags} {sig : List UInt8}
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Impl.ISA.X86.Execute (EncodingReturned)

open BtcLean.Impl.ISA.Spend (PushSequence)
open BtcLean.Impl.ISA.RV64.EngineWitness (live old window separate outside)
open BtcLean.Impl.ISA.X86.EngineWitness (permissions readable writable)
open BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
open BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

variable {i : Nat} {signature key : BtcLean.Script.Token} {method : UInt8}
  {a u v : State}

open BtcLean.Impl.ISA.Spend (DerFailure)
open BtcLean.Impl.ISA.X86.Execute (derOffset)

open BtcLean.Impl.ISA.Tokenizer (errorType)
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.X86.Execute (derLink)
open BtcLean.Impl.ISA.Spend.DerFailure (localError)

variable {fault : DerFailure} {z c : State}


/-- Successful checks return to the caller with a checked path to
key parsing. A failed check takes seven more cycles to enter the
conversion helper with the selected error object. -/
def EncodingBoundary (m : Memory) (flags : BtcLean.Script.Flags) (i : Nat)
    (signature key : BtcLean.Script.Token) (method : UInt8) (t u : State)
    (n : Nat) (c : State) : Prop :=
  ∃ k z, ParserEncoding u flags signature.data method k z ∧
    ((checkSignatureEncoding flags signature.data = .ok () ∧ c = z ∧ n = k ∧
        ∃ out, KeyParserCall m flags i signature key method t u out ∧
          CheckedTrace permissions c out) ∨
      (checkSignatureEncoding flags signature.data = .error .sigDer ∧ n = k + 7 ∧
        ∃ fault, DerErrorEntry u z fault ∧ DerBoxCall fault z c))

/-- A single processor run from the reached encoding call returns
success to the parser or takes the checked CALL to runtime.convT. -/
theorem btcd_encoding_request
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    Segment permissions u (EncodingBoundary m flags i signature key method t u) ∧
      ConcreteSegment permissions u (EncodingBoundary m flags i signature key method t u) := by
  have stage : Segment permissions { u with flags := .unknown }
      (EncodingBoundary m flags i signature key method t u) := by
    apply (parser_encoding entry parser verifier seq).thenRun
    intro k z checked
    rcases checked.2.2.1 with ⟨ok, ret⟩ | ⟨bad, _⟩
    · exact Segment.stop (by rw [(checked.2.2.2.1 ok).1]; decide)
        ⟨k, z, checked, .inl ⟨ok, rfl, rfl, entry.parseKeyAfter parser verifier seq ret⟩⟩
    obtain ⟨fault, error⟩ := checked.errorEntry bad
    exact (btcd_error_box entry error).mono fun j c done =>
      ⟨k, z, checked, .inr ⟨bad, by rw [done.1], fault, error, done.2⟩⟩
  apply stage.withCaller
  rintro _ c ⟨k, z, check, (⟨_, rfl, _⟩ | ⟨_, _, fault, _, call⟩)⟩
  · exact check.2.1
  exact check.2.1.trans call.trace

/-- Every realized endpoint supplies the observed parser success or
the precise physical stack and source words of the service request. -/
theorem EncodingBoundary.observe {ram : Contents} {bias n : Nat} {q initial : Regs}
    (h : EncodingBoundary m flags i signature key method t u n c)
    (realized : Realizes false bias initial c ram q) :
    (checkSignatureEncoding flags signature.data = .ok () ∧
      ObservedParser u flags signature.data bias ram q) ∨
    (checkSignatureEncoding flags signature.data = .error .sigDer ∧
      ∃ fault, ObservedBox fault bias ram q) := by
  obtain ⟨_, _, checked, (⟨ok, rfl, _⟩ | ⟨bad, _, fault, _, call⟩)⟩ := h
  · exact .inl ⟨ok, checked.observe realized⟩
  exact .inr ⟨bad, fault, observe_box call realized⟩

#assert_axioms btcd_encoding_request
#assert_axioms EncodingBoundary.observe

end BtcLean.Impl.ISA.X86.Rattle
