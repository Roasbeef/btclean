import BtcLean.Impl.ISA.X86.EngineWitnessFlagChoice
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierConstructed

/-!
  # The x86-64 verifier constructor returns to the flagged CHECKSIG

  The linked parser returns a record to its constructor. The
  constructor clears its caller's output, installs the parsed fields
  only on success and returns the original error interface.

  Checked claims:
  * Both callees return through their checked links.
  * The 288-byte result is zero on failure. On success its tag, slices
    and hash method come from the original arguments.
  * The selected engine fields and mapped error object remain present.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a t p u w y : State} {flags : Script.Flags} {sig : List UInt8}

/-- Both enclosing calls return with either the verifier record or
the linked parse error. The result still names this engine. -/
structure VerifierResult (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (p y b d : State) : Prop where
  /-- The enclosing parser retires its own return instruction. -/
  record : VerifierRecord p y b
  /-- The constructor returns to the measured continuation of CHECKSIG. -/
  built : KeyHash.Constructed b d
  /-- The two error tests depend solely on the key and signature parser responses. -/
  accepted : d.regs 0 = 0 ↔
    keyParses key.data = true ∧ signatureParses signature.data.dropLast = true
  /-- A successful return has a base-verifier tag and all measured argument fields. -/
  payload : d.regs 0 = 0 → readLE d.mem (d.regs 4) 1 = 1 ∧
    VerifierFields p d.mem (d.regs 4 + 8) (method.toBitVec.zeroExtend 64)
  /-- A failure keeps both linked error words and clears all 36 output words. -/
  failed : d.regs 0 ≠ 0 → d.regs 0 = btcdAMD64ErrorStringITabBase ∧
    d.regs 3 = btcdAMD64ECDSAParseErrorBase ∧
    ∀ j, j < 36 → readLE d.mem (d.regs 4 + word (8 * j)) 8 = 0
  /-- The original parse error and its complete string are mapped in the caller. -/
  issue : ParseIssue d.mem
  /-- The receiver retains its selected input index, flags, transaction and mode pointers. -/
  fields : ConstructorView m d.mem flags i
  /-- All protected caller memory survives both returns. -/
  kept : Core.Heap.Preserved live old 296 m d.mem

/-- The checked parser and constructor links return the actual verifier
record or a cleared result for every computed parse response. -/
theorem ParserResult.build (result : ParserResult m flags i signature key method p u w)
    (choice : VerifierSelected p w y) (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (data : Segment.Installed m verifierData) :
    ∃ b d, VerifierResult m flags i signature key method p y b d := by
  have code := (parser.code (base := btcdAMD64ParseBaseSigVerifierBase)
    (bytes := btcdAMD64ParseBaseSigVerifier) 4 rfl).after result.run.start.1.kept
  rw [← result.run.regs.2.2.2.2.2.2.2.1, ← choice.mem] at code
  obtain ⟨_, _, base⟩ := verifier.path
  obtain ⟨b, back⟩ := choice.returnsWith result.run parser.path parser.engine base code
  obtain ⟨_, _, _, ret, _⟩ := choice.callerWith result.run parser.path base
  have initial := verifier.loaded.base.after (parser.path.kept.trans (back.kept choice result.run))
  obtain ⟨d, done⟩ := back.constructWith ret initial
  have kept := parser.kept.trans (done.kept back choice result.run)
  refine ⟨b, d, back, done, done.accepted back choice result.run,
    done.payload back choice result.run, ?_, parseIssue data kept, ?_, kept⟩
  · intro error
    obtain ⟨tag, ptr⟩ := done.failed back choice result.run error
    exact ⟨tag, ptr, done.empty error⟩
  apply parser.fields.after
  intro addr n read
  exact done.through back choice result.run _ _
    (read.apart (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
