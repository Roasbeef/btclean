import RattleEncodingObserved
import BtcLean.Impl.ISA.X86.EngineWitnessFlagKey
import BtcLean.Impl.ISA.X86.EngineWitnessDerErrorEntry

/-!
  # Reusing the processor's exact returned or failing state

  On success the parser resumes at +269 and executes its checked
  linked continuation through the key encoding check to the key
  service. On failure each constructor address identifies the
  corresponding entry for the error-conversion proof.

  Checked claims:
  * The set of observed failure PCs is exactly the linked constructor set.
  * The same processor endpoint supplies either the parser continuation
    or the error-construction frame.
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

private def failures : List DerFailure :=
  [.tooShort, .tooLong, .sequenceTag, .sequenceLength, .missingSTag, .missingSLength,
   .totalLength, .rTag, .emptyR, .negativeR, .paddedR, .sTag, .emptyS, .negativeS, .paddedS]

/-- The fifteen measured constructor sites are precisely the offsets
used by the linked DER error-entry predicates. -/
theorem encoding_error_iff (pc : Word) :
    encodingErrorPC pc = true ↔
      ∃ fault : DerFailure, pc = btcdAMD64CheckSignatureEncodingBase + derOffset (some fault) := by
  have all (fault : DerFailure) : fault ∈ failures := by cases fault <;> decide
  change failures.any (fun fault =>
    pc == btcdAMD64CheckSignatureEncodingBase + derOffset (some fault)) = true ↔ _
  simp only [List.any_eq_true, all, true_and, beq_iff_eq]

/-- A failing processor endpoint supplies the exact constructor
address, checked prefix and live frame used by the linked continuation. -/
theorem ParserEncoding.errorEntry {k : Nat} (endAt : ParserEncoding u flags sig method k v)
    (bad : checkSignatureEncoding flags sig = .error .sigDer) :
    ∃ fault, DerErrorEntry u v fault := by
  obtain ⟨_, path, stop, _⟩ := endAt
  rcases stop with ⟨ok, _⟩ | ⟨_, site, mem, fs, stack, bp, g, lo, hi, _⟩
  · rw [bad] at ok
    contradiction
  obtain ⟨fault, pc⟩ := (encoding_error_iff _).mp site
  exact ⟨fault, path, pc, ⟨stack, bp⟩, mem, g, fs, lo, hi⟩

/-- The encoding segment's reached state is the initial state for
the next checked x86-64 parser trace, or the error frame itself. -/
def EncodingContinuation (m : Memory) (flags : BtcLean.Script.Flags) (i : Nat)
    (signature key : BtcLean.Script.Token) (method : UInt8) (t u : State)
    (k : Nat) (v : State) : Prop :=
  ParserEncoding u flags signature.data method k v ∧
  ((checkSignatureEncoding flags signature.data = .ok () ∧
      ∃ out, KeyParserCall m flags i signature key method t u out ∧
        CheckedTrace permissions v out) ∨
    (checkSignatureEncoding flags signature.data = .error .sigDer ∧
      ∃ fault, DerErrorEntry u v fault))

/-- A real encoding run either supplies the checked trace from the
same RET result to key parsing, or reaches the selected DER constructor.
The strict and disabled success paths use the same caller continuation. -/
theorem btcd_encoding_continuation
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    ConcreteSegment permissions u (EncodingContinuation m flags i signature key method t u) := by
  obtain ⟨k, v, trace, observed, run⟩ := (btcd_parser_encoding entry parser verifier seq).2
  refine ⟨k, v, trace, ⟨observed, ?_⟩, run⟩
  rcases observed.2.2.1 with ⟨ok, ret⟩ | ⟨bad, _⟩
  · exact .inl ⟨ok, entry.parseKeyAfter parser verifier seq ret⟩
  exact .inr ⟨bad, observed.errorEntry bad⟩

#assert_axioms encoding_error_iff
#assert_axioms ParserEncoding.errorEntry
#assert_axioms btcd_encoding_continuation

end BtcLean.Impl.ISA.X86.Rattle
