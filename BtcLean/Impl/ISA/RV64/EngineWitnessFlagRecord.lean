import BtcLean.Impl.ISA.RV64.EngineWitnessFlagChoice
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierConstructed

/-!
  # The RV64 verifier constructor returns to the flagged CHECKSIG

  The linked parser returns a record to its constructor. The
  constructor clears its caller's output, installs the parsed fields
  only on success and returns the original error interface.

  Checked claims:
  * The proof uses the saved signature and parser frame for either key length.
  * Both callees return through their checked links.
  * The 288-byte result is zero on failure. On success its tag, slices
    and hash method come from the original arguments.
  * The selected engine fields and mapped error object remain present.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State readLE)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {t p u w y : State} {flags : Script.Flags}

/-- Both enclosing calls return with either the verifier record or
the linked parse error. The result still names this engine. -/
structure VerifierResult (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (p w y b d : State) : Prop where
  /-- The enclosing parser retires its own return instruction. -/
  record : VerifierRecord p w y b
  /-- The constructor returns to the measured continuation of CHECKSIG. -/
  built : KeyHash.Constructed b d
  /-- The two error tests depend solely on the key and signature parser responses. -/
  accepted : d.regs 10 = 0 ↔
    keyParses key.data = true ∧ signatureParses signature.data.dropLast = true
  /-- A successful return has a base-verifier tag and all measured argument fields. -/
  payload : d.regs 10 = 0 → readLE d.mem (checkSigSP + 8) 1 = 1 ∧
    VerifierFields p d.mem method
  /-- A failure keeps both linked error words and clears all 36 output words. -/
  failed : d.regs 10 ≠ 0 → d.regs 10 = btcdRV64ErrorStringITabBase ∧
    d.regs 11 = btcdRV64ECDSAParseErrorBase ∧
    ∀ j, j < 36 → readLE d.mem (checkSigSP + 8 + word (8 * j)) 8 = 0
  /-- The original parse error and its complete string are mapped in the caller. -/
  issue : ParseIssue d.mem
  /-- The receiver retains its selected input index, flags, transaction and mode pointers. -/
  fields : ConstructorView m d.mem flags i
  /-- All protected caller memory survives both returns. -/
  kept : Core.Heap.Preserved live old 296 m d.mem

/-- The parser frame and selected branch produce the actual returned
verifier record, including the cleared result on failure. -/
theorem ParserResult.buildWithFrame (result : ParserResult m flags i signature key method p u w)
    (choice : VerifierSelected p w y) (parser : SignatureParserFrame m flags i signature t p)
    (data : Segment.Installed m verifierData) :
    ∃ b d, VerifierResult m flags i signature key method p w y b d := by
  have code := (parser.code (base := btcdRV64ParseBaseSigVerifierBase)
    (bytes := btcdRV64ParseBaseSigVerifier) 6 rfl).after result.run.start.1.kept
  have initial := (parser.code (base := btcdRV64NewBaseSigVerifierBase)
    (bytes := btcdRV64NewBaseSigVerifier) 7 rfl).after result.run.start.1.kept
  rw [← result.run.regs.2.2.2.1, ← choice.mem] at code initial
  obtain ⟨b, back⟩ := choice.recordWith parser.engine code
  obtain ⟨d, done⟩ := back.constructWith choice initial
  have kept := parser.kept.trans (done.keptWith back choice result.run)
  refine ⟨b, d, back, done, done.acceptedWith back result.run,
    fun ok => ⟨(done.filled ok).1, done.fieldsWith back result.run ok⟩, ?_,
    parseIssue data kept, ?_, kept⟩
  · intro error
    obtain ⟨tag, ptr, _⟩ := done.rejectedWith back result.run error
    exact ⟨tag, ptr, done.empty error⟩
  apply parser.fields.after
  intro addr n read
  exact done.throughWith back choice result.run _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))

/-- The checked parser and constructor links return the actual verifier
record or a cleared result for every computed parse response. -/
theorem ParserResult.build (result : ParserResult m flags i signature key method p u w)
    (choice : VerifierSelected p w y) (parser : ParserCall m flags i signature key t p)
    (data : Segment.Installed m verifierData) :
    ∃ b d, VerifierResult m flags i signature key method p w y b d :=
  result.buildWithFrame choice parser.signatureFrame data

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
