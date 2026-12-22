import BtcLean.Impl.ISA.X86.EngineWitnessFlagRecord
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierClassified

/-!
  # The x86-64 CHECKSIG branch after the verifier copies

  The linked handler copies the 288-byte verifier twice, reloads
  the original signature length and branches on the actual error
  tag. A parse error reaches the allocation and classifier services.
  Success calls the linked verifier on the measured receiver.

  Checked claims:
  * The selected flags and transaction survive both copies and calls.
  * The nil arm enters the verifier with all the expected fields.
  * Every classifier reply on failure supplies a false Boolean.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {sig pk hash : List UInt8}

/-- The extra classifier code and type descriptors belong to the
same installed image as the original transaction and scripts. -/
theorem routeExtras
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments)) :
    Segment.Installed m verifierExtras := by
  apply ok.subset (by decide +kernel)
  intro seg mem
  have seen : seg ∈ verifierSegments := by
    rw [verifierSegments, List.mem_insertionSort, List.mem_append]
    exact Or.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_append.mpr (.inl mem))))))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl seen)))

/-- The original activation executes both loops and calls the verifier
or the parse-error allocator, according to the constructor's interface. -/
structure HandlerRoute (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (p d q r : State) : Prop where
  /-- The measured loop copies the output twice and tests the saved error. -/
  copy : Copied signature d q
  /-- The linked handler reaches the selected callee. -/
  route : Routed q r
  /-- The failure arm retains both scratch choices and the checked Boolean result. -/
  classified : Classified signature key q r
  /-- The verifier receives the complete measured record on success. -/
  payload : q.regs 7 = 0 → readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2331 ∧
    readLE r.mem (r.regs 0) 1 = 1 ∧
    VerifierFields p r.mem (r.regs 0 + 8) (method.toBitVec.zeroExtend 64)
  /-- The original transaction header, flags and input index are still present. -/
  fields : ConstructorView m r.mem flags i
  /-- Both copies and the next call preserve all protected caller bytes. -/
  kept : Core.Heap.Preserved live old 296 m r.mem

/-- Both constructor outcomes reach the corresponding real CHECKSIG
callee. The error arm takes the checked bypass after two service calls. -/
theorem VerifierResult.route (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (images : Segment.Installed m (SplitFixture.parts i count sig pk verifierSegments))
    (digest : Segment.Installed m (DigestLayout.parts i count sig pk)) :
    ∃ q r, HandlerRoute m flags i signature key method p d q r := by
  have data := parserData images
  have code := routeCode digest data (routeExtras images)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, call⟩ := check.path
  obtain ⟨q, copy⟩ := back.built.resumeWith back.record choice result.run verifier.path
    parser.path verifier.loaded call
  have kept := back.kept.trans copy.kept
  obtain ⟨r, run⟩ := copy.route (code.after kept)
  have both := run.classifiedWith copy back.built back.record choice result.run verifier.path
    parser.path parser.kept parser.guard call data
  refine ⟨q, r, copy, run, both,
    fun ok => (run.receiver copy back.built back.record choice result.run ok).2,
    ?_, kept.trans run.kept⟩
  apply back.fields.after
  intro addr n read
  refine (run.frame _ _ (read.apart ?_ ?_)).trans (copy.frame _ _ (read.apart ?_ ?_))
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
