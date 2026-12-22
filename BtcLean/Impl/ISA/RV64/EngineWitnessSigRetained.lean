import BtcLean.Impl.ISA.RV64.EngineWitnessSigLocals

/-!
  # RV64 verifier state through allocation and classification

  Checked claims:
  * The two objects and every dispatcher read above the active locals
    survive the constructor copies and the modeled error services.
  * The retained range includes the original transaction and script bytes.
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

variable {b d e p q r y z : State} {scratch temp : Memory}

/-- Active verifier work may change its own locals or use storage
above the two caller-owned objects. -/
def SigRetained (m heap : Memory) : Prop :=
  ∀ x n, Span (prior 2) x n → DisjointRead 0x7000 (issueScratch + 1024) x n →
    readLE heap x n = readLE m x n

/-- Caller protection composes across consecutive operations. -/
theorem SigRetained.trans {last : Memory} (first : SigRetained m heap)
    (next : SigRetained heap last) : SigRetained m last :=
  fun x n held gap => (next x n held gap).trans (first x n held gap)

/-- A linked local operation meets the same caller contract. -/
theorem SigLocals.retained (frame : SigLocals m heap) : SigRetained m heap :=
  fun x n _ gap => frame x n gap

/-- The continuation from the parser to the copied verifier changes
only stack locals up through the end of its second copy. -/
theorem Copied.localsWith {bits : Word} (copy : Copied signature d z) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key bits) :
    SigLocals t.mem z.mem :=
  (SigLocals.frame (built.throughWith back choice run) (by decide) (by decide)).trans
    (.frame copy.frame (by decide) (by decide))

/-- The copied verifier preserves the same caller words with clear flags. -/
theorem Copied.locals (copy : Copied signature d z) (built : Constructed b d)
    (back : VerifierRecord t w y b) (choice : VerifierSelected t w y)
    (run : ParseReturned t u w method signature key) :
    SigLocals t.mem z.mem :=
  copy.localsWith built back choice run

/-- Both service responses and the checked calls between them
preserve the dispatcher link and the two caller-owned objects. -/
theorem Skipped.retained (skip : Skipped signature p e) (answer : ClassAnswer temp q p)
    (call : ClassifyCall v q) (fresh : FreshIssue scratch r v)
    (issue : IssueCall z r) : SigRetained z.mem e.mem := by
  intro x n held gap
  have saved : Span issueLive x n :=
    ⟨held.1, fun j hj => ⟨(held.2 j hj).trans_le (by decide : (window 2).toNat ≤ issuePtr.toNat),
      (Nat.le_add_right _ 1024).trans (gap j hj)⟩⟩
  rw [skip.mem, answer.frame _ _ (fun j hj => le_trans (by decide) (gap j hj)),
    call.mem, fresh.caller.2.2.2.read saved, issue.2]
  exact savedIssue_read _ _ _ _
    (gap.storeField (issueScratch + 384) 8 (by decide))
    (gap.storeField (issueScratch + 728) 8 (by decide))

/-- The retained region contains every externally protected range. -/
theorem SigRetained.kept (held : SigRetained m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n span gap
  exact held x n (span.mono fun _ h => h.1.trans_le (by decide : 0x4000000 ≤ (window 2).toNat))
    (outside (by decide) (by decide) span gap)

/-- Engine fields and the dispatcher link are inside this protected region. -/
theorem SigRetained.read (held : SigRetained m heap) (x : Word) (n : Nat)
    (lo : (checkSigSP + 1024).toNat ≤ x.toNat)
    (hi : x.toNat + n ≤ (window 2).toNat) :
    readLE heap x n = readLE m x n :=
  held x n (priorSpan hi) (separate (by decide) (hi.trans (by decide)) (.inl lo))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
