import BtcLean.Impl.ISA.RV64.EngineWitnessSignatureParserFrame
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagAnswers
import BtcLean.Impl.ISA.RV64.EngineWitnessParseReturn

/-!
  # The actual RV64 byte parser return with the original flags

  The linked caller tests the computed parser responses. Either
  failure returns the mapped error string. Joint success returns
  the saved method with a nil interface, even when the method is zero.

  Checked claims:
  * The proof uses the saved signature and parser frame for either key length.
  * The real parser return selects the enclosing verifier's saved link.
  * The error word distinguishes failure independently of the method byte.
  * A failure excludes independent ECDSA verification for every digest.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {s t u : State} {flags : Script.Flags} {sig pk : List UInt8}

/-- The linked parse-error data belongs to the same installed image
as the flags, selected input and both scripts. -/
theorem parserData
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m verifierData := by
  apply ok.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inr mem))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The actual parser return carries the selected method on success
or the exact file-backed error on failure. -/
structure ParserResult (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (t u w : State) : Prop where
  /-- The terminal return and all associated error data are present. -/
  run : ParseReturned t u w method signature key (btcdFlagArgument flags)
  /-- The interface is nil exactly when both service results are true. -/
  accepted : w.regs 11 = 0 ↔
    keyParses key.data = true ∧ signatureParses signature.data.dropLast = true
  /-- The method is returned exactly on joint success. -/
  value : w.regs 10 = if keyParses key.data && signatureParses signature.data.dropLast
    then method.toBitVec.zeroExtend 64 else 0
  /-- On failure the two words name the linked interface table and data object. -/
  error : w.regs 11 ≠ 0 → w.regs 11 = btcdRV64ErrorStringITabBase ∧
    w.regs 12 = btcdRV64ECDSAParseErrorBase
  /-- A non-nil interface rules out signature verification for any digest. -/
  rejected : w.regs 11 ≠ 0 → ∀ digest,
    Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest = false
  /-- The receiver still exposes the original flags and selected input fields. -/
  fields : ConstructorView m w.mem flags i
  /-- The caller's live regions are outside every permitted write. -/
  kept : Core.Heap.Preserved live old 296 m w.mem

/-- The saved parser frame and reached exit determine the method byte,
error interface and return to the verifier for either key length. -/
theorem AnswerState.returnsWithFrame (exit : AnswerState m flags i signature key method t u)
    (parser : SignatureParserFrame m flags i signature s t)
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    ∃ w, ParserResult m flags i signature key method t u w := by
  obtain ⟨w, run⟩ := exit.exit.returns parser.kept (parser.code 5 rfl)
    parser.path.links.1 (parserData ok)
  have heap : w.mem = u.mem := run.regs.2.2.2.1
  obtain ⟨_, _, _, _, value, tag, ptr⟩ := run.regs
  refine ⟨w, run, run.acceptedWith, value, ?_, run.rejectedWith, ?_, ?_⟩
  · intro err
    have failed : ¬(keyParses key.data && signatureParses signature.data.dropLast) = true := by
      rw [Bool.and_eq_true]
      exact fun ok => err (run.acceptedWith.mpr ok)
    rw [ite_eq_right failed] at tag ptr
    exact ⟨tag, ptr⟩
  · rw [heap]
    exact exit.fields
  rw [heap]
  exact exit.kept

/-- For every reached key failure or signature reply, the mapped
parser returns the corresponding method and full error interface. -/
theorem AnswerState.returns (exit : AnswerState m flags i signature key method t u)
    (parser : ParserCall m flags i signature key s t)
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    ∃ w, ParserResult m flags i signature key method t u w :=
  exit.returnsWithFrame parser.signatureFrame ok

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
