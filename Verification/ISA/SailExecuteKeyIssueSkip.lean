import SailExecuteKeyIssueCall

/-!
  # The zero result after error classification

  A failed parse returns an ordinary parsing error. Its dynamic
  type differs from the requested script error. The measured
  classifier response therefore takes the zero-result arm.

  Checked claims:
  * The paired branch reaches the common CHECKSIG result test
      with a zero bit and the original engine, length and link.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open PushFixture (ram below)
open EngineWitness (separate)
open EngineWitness.KeyHash (checkSigSP IssueCall issueCaller FreshIssue ClassifyCall ClassAnswer
  Skipped)
open Execute (skipSigVerifier savedIssue_read)

set_option maxRecDepth 65536

variable {scratch temp : Memory} {signature : Script.Token} {r z v q p : State}

/-- The original classifier result leads to a zero signature bit,
with the same caller and dispatcher link in both semantics. -/
theorem skipVerification (answer : ClassAnswer temp q p)
    (call : ClassifyCall v q) (fresh : FreshIssue scratch r v)
    (issue : IssueCall z r)
    (tag : readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase)
    (link : readLE z.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760)
    (vm : readLE z.mem (checkSigSP + 1096) 8 = EngineWitness.window 0)
    (len : readLE z.mem (checkSigSP + 360) 8 = word signature.data.length) :
    ∃ e, Skipped signature p e ∧ Relation.ReflTransGen (PairedIn ram RouteImages) p e := by
  have code := call.code.after answer.kept
  have exit := answer.site.1.trans call.site.2.1
  have pc := answer.read call fresh (x := checkSigSP + 384) (n := 8)
    (by decide) (by decide)
  have error := pc.trans tag
  obtain ⟨e, trace, stop, bit, top, g, n, actual, receiver, mem⟩ :=
    skipSigVerifier (p := routePolicy) code.handler.1
      (member_access .handler code.handler.2.1) (below (by decide))
      (by decide) answer.site.2.1 answer.site.2.2.2 (by rw [error]; decide)
  rw [← exit] at trace
  obtain ⟨checked, paired⟩ := routeStep code trace (by rw [stop]; decide)
  refine ⟨e, ⟨checked, stop, mem, ⟨top, g.trans answer.site.2.2.1⟩,
    ⟨bit, actual.trans error⟩, ⟨receiver.trans ?_, n.trans ?_⟩, ?_⟩, paired⟩
  · rw [answer.read call fresh (by decide) (by decide), issue.2, savedIssue_read _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), vm]
  · rw [answer.read call fresh (by decide) (by decide), issue.2, savedIssue_read _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), len]
  rw [mem, answer.link, call.mem,
    fresh.caller.2.2.2.read (issueCaller (by decide) (by decide)),
    issue.2, savedIssue_read _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), link]

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.skipVerification

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
