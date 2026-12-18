import SailExecuteKeyReplySplit

/-!
  # The service choices at both parser calls

  The original response function fixes its state once scratch
  and the invocation are supplied. Keep that equality visible
  for arbitrary admitted responses and for concrete witnesses.

  Checked claims:
  * Every admitted key result reaches its own linked branch.
  * A parsed key admits a signature answer on every scratch.
  * The ordinary parser continuation holds on this same path.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness.KeyHash (ParseExit Parsed parseReply)
open Spend (keyParses)

set_option maxRecDepth 65536

variable {signature key : Script.Token} {t out v : State} {method : UInt8} {P Q : State → Prop}

/-- Every permitted scratch combination gives a concrete key
reply and the actual state from which the parser will return. -/
theorem ParserReplies.witness (run : ParserReplies t out method signature key P)
    (keyScratch sigScratch : Memory) :
    ∃ v w y, KeyBranch t out method signature key keyScratch v w ∧
      SignatureReply t v w method signature key sigScratch y ∧ P y := by
  obtain ⟨v, w, branch, next⟩ := run.2 keyScratch
  obtain ⟨y, answer, post⟩ := next sigScratch
  exact ⟨v, w, y, branch, answer, post⟩

/-- For every admitted key response, the same checked branch
supports each permitted signature reply. A failed key instead
resumes directly, with no signature service. -/
theorem ParserReplies.resume (run : ParserReplies t out method signature key P)
    {keyScratch : Memory} (actual : parseReply keyScratch out = some v) :
    ∃ w, KeyBranch t out method signature key keyScratch v w ∧
      if keyParses key.data then
        ∀ sigScratch, (∃ y, parseReply sigScratch w = some y) ∧
          ∀ y, parseReply sigScratch w = some y →
            SignatureReply t v w method signature key sigScratch y ∧ P y
      else ParseExit t method signature key w ∧ P w := by
  obtain ⟨u, w, branch, next⟩ := run.2 keyScratch
  obtain rfl := Option.some.inj (actual.symm.trans branch.1.reply)
  refine ⟨w, branch, ?_⟩
  split <;> rename_i ok
  · intro sigScratch
    obtain ⟨z, answer, post⟩ := next sigScratch
    have reply := answer.2
    rw [ite_eq_left ok] at reply
    refine ⟨⟨z, reply.reply⟩, fun y adm => ?_⟩
    obtain rfl := Option.some.inj (adm.symm.trans reply.reply)
    exact ⟨answer, post⟩
  obtain ⟨y, answer, post⟩ := next keyScratch
  have arm := answer.2
  rw [ite_eq_right ok] at arm
  exact arm.1 ▸ And.intro answer.1 post

/-- A subsequent paired segment can start from the reached exit
under every earlier scratch and response choice. -/
theorem ParserReplies.extend (run : ParserReplies t out method signature key P)
    (step : ∀ y, ParseExit t method signature key y → P y → Q y) :
    ParserReplies t out method signature key Q := by
  refine ⟨run.1, fun first => ?_⟩
  obtain ⟨v, w, branch, next⟩ := run.2 first
  refine ⟨v, w, branch, fun second => ?_⟩
  obtain ⟨y, answer, post⟩ := next second
  exact ⟨y, answer, step y answer.1 post⟩

/-- The paired execution satisfies the ordinary parser client
with exactly its original reply quantifiers. -/
theorem ParserReplies.client (run : ParserReplies t out method signature key P) :
    Parsed t out method signature key P := by
  refine ⟨run.1, fun first => ?_⟩
  obtain ⟨v, w, ⟨reply, pc, path, _, held, _, branch⟩, next⟩ := run.2 first
  refine ⟨v, w, reply, pc, path, held, ?_⟩
  split at branch <;> rename_i ok
  · rw [ite_eq_left ok]
    obtain ⟨ptr, len, cap, req⟩ := branch
    refine ⟨ptr, len, cap, req, fun second => ?_⟩
    obtain ⟨y, answer, post⟩ := next second
    exact ⟨y, by simpa only [ite_eq_left ok] using answer.2, post⟩
  rw [ite_eq_right ok]
  obtain ⟨y, answer, post⟩ := next first
  have arm := answer.2
  rw [ite_eq_right ok] at arm
  exact ⟨branch.1, branch.2, arm.1 ▸ post⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParserReplies.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParserReplies.resume
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParserReplies.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.ParserReplies.client

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
