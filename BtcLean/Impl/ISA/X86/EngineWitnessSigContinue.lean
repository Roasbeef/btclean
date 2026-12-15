import BtcLean.Impl.ISA.X86.EngineWitnessSigStored

/-!
  # Extending the x86-64 classifier's reached states

  Checked claims:
  * The parser-success path still reaches the linked verifier.
  * On failure the continuation starts at the state after the
    classifier and the checked verifier skip.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)


variable {f last : State}


variable {P Q : State → Prop}

/-- A continuation over the parse-error path for both independent
service responses. The other path is the actual verification call. -/
def ClassifiedThrough (signature key : Script.Token) (q r : State) (post : State → Prop) : Prop :=
  (q.regs 7 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) ∧
  if q.regs 7 = 0 then SigVerifierCall q r else
    IssueCall q r ∧
    (∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false) ∧
    ∀ scratch temp, ∃ a c p e, FreshIssue scratch r a ∧ ClassifyCall a c ∧
      ClassAnswer temp c p ∧ Skipped signature p e ∧ post e

/-- A property of each reached skip state extends the original
classification, with the allocated object and both replies unchanged. -/
theorem Classified.extend (prior : Classified signature key q r)
    (next : ∀ {scratch temp a c p e}, IssueCall q r → FreshIssue scratch r a →
      ClassifyCall a c → ClassAnswer temp c p → Skipped signature p e → P e) :
    ClassifiedThrough signature key q r P := by
  refine ⟨prior.1, ?_⟩
  have run := prior.2
  split at run
  next ok => rwa [ite_eq_left ok]
  next bad =>
    rw [ite_eq_right bad]
    refine ⟨run.1, run.2.1, fun scratch temp => ?_⟩
    obtain ⟨a, c, p, e, fresh, site, answer, skip⟩ := run.2.2 scratch temp
    exact ⟨a, c, p, e, fresh, site, answer, skip, next run.1 fresh site answer skip⟩

/-- Extending a classification preserves all earlier response choices. -/
theorem ClassifiedThrough.continueWith (prior : ClassifiedThrough signature key q r P)
    (next : ∀ e, P e → Q e) : ClassifiedThrough signature key q r Q := by
  refine ⟨prior.1, ?_⟩
  have run := prior.2
  split at run
  next ok => rwa [ite_eq_left ok]
  next bad =>
    rw [ite_eq_right bad]
    refine ⟨run.1, run.2.1, fun scratch temp => ?_⟩
    obtain ⟨a, c, p, e, fresh, site, answer, skip, here⟩ := run.2.2 scratch temp
    exact ⟨a, c, p, e, fresh, site, answer, skip, next e here⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
