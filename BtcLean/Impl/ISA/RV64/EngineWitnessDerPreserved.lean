import BtcLean.Impl.ISA.RV64.EngineWitnessDerAnswer

/-!
  # RV64 caller reads after a typed error assignment

  The conversion object, fresh target and callee stack are separate from
  the dispatch frame. CHECKSIG can reload its own object and original link
  after the assignment, for any permitted values in the two private stacks.

  Checked claims:
  * The handler can reload its error pair and return address.
  * The caller and higher interpreter frames survive the spills and services.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash
open TokenizerImages

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}
  {fault : DerFailure} {d q r c p e y result final : State} {scratch temp : Memory}
  {sig h : List UInt8}

/-- Both external replies preserve the specified reads outside the
private stack, classifier arguments and the fresh assignment. -/
theorem DerAnswer.before (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    {x : Word} {n : Nat} (held : RV64.Span issueLive x n)
    (gap : DisjointRead (checkSigSP + 8) 32 x n) :
    readLE p.mem x n = readLE r.mem x n := by
  have low : DisjointRead 0x7000 (DerFailure.stackSize checkSigSP) x n :=
    fun j hj => (held.2 j hj).2
  rw [answer.effect.read _ _ low gap (issueSpace.apart held), site.memory,
    fresh.caller.2.2.2.read held]

/-- The caller keeps the same saved values through CHECKSIG's spills,
the fresh allocation and the positive classification. -/
theorem DerAnswer.higher (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    (issue : DerIssue fault q r) (copied : DerCopied m fault signature a d q) :
    HashKept a.mem p.mem := by
  have first := HashKept.stack (derIssueFrame issue.issue) (by decide) (by decide)
  intro x n held gap depth
  have earlier : RV64.Span issueLive x n :=
    ⟨held.1, fun j hj => ⟨(held.2 j hj).trans_le (by decide),
      le_trans (by decide) (gap j hj)⟩⟩
  have far : DisjointRead (checkSigSP + 8) 32 x n := by
    have apart := gap.storeField (checkSigSP.toNat + 8 - 0x7000) 32 (by decide)
    rw [show (0x7000 : Word) + BitVec.ofNat 64 (checkSigSP.toNat + 8 - 0x7000) =
      checkSigSP + 8 from by decide] at apart
    exact apart
  rw [answer.before site fresh earlier far,
    first _ _ held gap depth, copied.higher _ _ held gap depth]

/-- The restored error pair names the original box and the saved link
still returns to the dispatcher's CHECKSIG continuation. -/
theorem DerAnswer.reload (answer : DerAnswer temp c p)
    (site : DerClassify fault v c) (fresh : FreshIssue scratch r v)
    (issue : DerIssue fault q r) (copied : DerCopied m fault signature a d q) :
    readLE p.mem (checkSigSP + 384) 8 = btcdRV64ErrorITabBase ∧
    readLE p.mem (checkSigSP + 728) 8 = window 5 ∧
    readLE p.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (answer.before site fresh (issueCaller (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans issue.tag
  · exact (answer.before site fresh (issueCaller (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans issue.object
  exact (answer.before site fresh (issueCaller (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans
    ((derIssueFrame issue.issue _ _ (separate (by decide) (by decide) (by decide))).trans
      copied.dispatch)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
