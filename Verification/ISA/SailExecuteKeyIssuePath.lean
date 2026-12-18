import SailExecuteKeyIssueSkip

/-!
  # All paired replies on the failed-parse branch

  Each earlier parser run fixes an error interface at the copy
  site. Every subsequent allocation and classification uses that
  same interface and the original dispatch link.

  Checked claims:
  * All scratch choices produce actual paired classifier calls
      and the zero-result continuation on the failed branch.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram)
open Spend (PushSequence)
open EngineWitness (separate low)
open EngineWitness.KeyHash (verifierDataInstalled IssueCall FreshIssue ClassifyCall ClassAnswer
  Skipped)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out v w y z b d r : State} {method : UInt8}

/-- These are the two actual service replies and paired clients
from the allocation to the zero signature result. -/
structure IssuePath (signature : Script.Token) (z r : State) (scratch temp : Memory)
    (v q p e : State) : Prop where
  /-- The original issue is a concrete typed allocation. -/
  issue : IssueCall z r
  /-- That request is served from fresh storage. -/
  fresh : FreshIssue scratch r v
  /-- The classifier sees the saved error and the allocated object. -/
  call : ClassifyCall v q
  /-- The measured handler and trampoline reach that same call. -/
  jump : Relation.ReflTransGen (PairedIn ram RouteImages) v q
  /-- The two distinct types yield the actual negative response. -/
  answer : ClassAnswer temp q p
  /-- The handler omits ECDSA verification and keeps the zero bit. -/
  skip : Skipped signature p e
  /-- The paired client uses this exact response to reach the test. -/
  resume : Relation.ReflTransGen (PairedIn ram RouteImages) p e

/-- The failure continuation follows both paired clients for every
assignment of their independent scratch memories. -/
def Issues (signature : Script.Token) (z r : State) (next : State → Prop) : Prop :=
  ∀ scratch temp, ∃ v q p e, IssuePath signature z r scratch temp v q p e ∧ next e

/-- Each failed constructor reaches an actual zero-result test in the
paired handler under the two original service contracts. -/
theorem RoutePath.issues (route : RoutePath signature d z r) (built : BuildPath t w y b d)
    (ret : ParserReturn t v w method signature key)
    (path : ParsePath tx i input h signature key a s t u out method)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20)
    (bad : z.regs 13 ≠ 0) :
    Issues signature z r (fun e => e.regs 10 = 0) := by
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have data := verifierDataInstalled valid fit unlock size input
  have entry := path.entry.encoding.parser
  obtain ⟨choice, _, back, _, output, _⟩ := built
  obtain ⟨issue, tag, obj, _⟩ :=
    route.call.failure route.copy output back choice ret.1 entry data bad
  have hold := ((output.kept back choice ret.1).trans route.copy.kept).trans route.call.kept
  have guard := (hold _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans
    entry.guard
  obtain ⟨link, vm, len⟩ := route.copy.links output back choice ret.1 entry
  intro scratch temp
  obtain ⟨j, fresh⟩ := issue.serve guard scratch
  obtain ⟨q, call, jump⟩ :=
    classifyCall fresh issue route.call.code tag obj guard data (entry.kept.trans hold)
  obtain ⟨p, answer⟩ := call.serve temp
  obtain ⟨e, skip, after⟩ := skipVerification answer call fresh issue tag link vm len
  exact ⟨j, q, p, e, ⟨issue, fresh, call, jump, answer, skip, after⟩, skip.result.1⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RoutePath.issues

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
