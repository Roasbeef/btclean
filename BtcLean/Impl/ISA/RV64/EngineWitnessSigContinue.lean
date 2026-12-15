import BtcLean.Impl.ISA.RV64.EngineWitnessSigStored

/-!
  # Following a failed RV64 signature parse

  Checked claims:
  * Every scratch choice yields a checked continuation from the same
    false branch.
  * The successful parse still reaches the verification method.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {z r : State} {P Q : State → Prop}

/-- The classifier has the original two outcomes. On a failed parse,
the continuation starts at the reached zero-result test. -/
def ClassifiedThrough (signature key : Script.Token) (z r : State)
    (post : State → Prop) : Prop :=
  (z.regs 13 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) ∧
  if z.regs 13 = 0 then SigVerifierCall z r else
    IssueCall z r ∧
    (∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false) ∧
    ∀ scratch temp, ∃ v q p e, FreshIssue scratch r v ∧ ClassifyCall v q ∧
      ClassAnswer temp q p ∧ Skipped signature p e ∧ post e

/-- The actual service replies and handler branch supply the continuation
for every pair of scratch choices. -/
theorem Classified.extend (prior : Classified signature key z r)
    (next : ∀ {scratch temp v q p e}, IssueCall z r → FreshIssue scratch r v →
      ClassifyCall v q → ClassAnswer temp q p → Skipped signature p e → P e) :
    ClassifiedThrough signature key z r P := by
  refine ⟨prior.1, ?_⟩
  have run := prior.2
  split at run
  next ok => rwa [ite_eq_left ok]
  next bad =>
    rw [ite_eq_right bad]
    refine ⟨run.1, run.2.1, fun scratch temp => ?_⟩
    obtain ⟨v, q, p, e, fresh, call, answer, skip⟩ := run.2.2 scratch temp
    exact ⟨v, q, p, e, fresh, call, answer, skip, next run.1 fresh call answer skip⟩

/-- Extending the failed branch retains the verifier entry on success. -/
theorem ClassifiedThrough.continueWith (prior : ClassifiedThrough signature key z r P)
    (next : ∀ e, P e → Q e) : ClassifiedThrough signature key z r Q := by
  refine ⟨prior.1, ?_⟩
  have run := prior.2
  split at run
  next ok => rwa [ite_eq_left ok]
  next bad =>
    rw [ite_eq_right bad]
    refine ⟨run.1, run.2.1, fun scratch temp => ?_⟩
    obtain ⟨v, q, p, e, fresh, call, answer, skip, post⟩ := run.2.2 scratch temp
    exact ⟨v, q, p, e, fresh, call, answer, skip, next e post⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
