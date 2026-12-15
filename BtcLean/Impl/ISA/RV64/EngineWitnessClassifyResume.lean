import BtcLean.Impl.ISA.RV64.EngineWitnessClassifyEffect

/-!
  # The RV64 parse failure rejoins CHECKSIG

  Checked claims:
  * The actual non-nil error tag bypasses sigVerifier.Verify.
  * The false bit, original receiver, signature length and dispatcher
    link remain available at the common test.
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

/-- The state at the common Boolean test after a failed parse. -/
structure Skipped (signature : Script.Token) (p e : State) : Prop where
  /-- Execution resumes at the classifier's return. -/
  trace : CheckedTrace permissions p e
  /-- Both branches of CHECKSIG use this instruction to test the result. -/
  pc : e.pc = btcdRV64OpcodeCheckSigBase + 2054
  /-- No memory writes occur on this edge. -/
  mem : e.mem = p.mem
  /-- The stack pointer and goroutine are still the original ones. -/
  top : e.regs 2 = checkSigSP ∧ e.regs 27 = 0x6000
  /-- The caller produced zero while retaining the original error. -/
  result : e.regs 10 = 0 ∧ e.regs 13 = btcdRV64ErrorStringITabBase
  /-- The receiver and signature length were reloaded from the saved slots. -/
  args : e.regs 16 = window 0 ∧ e.regs 11 = word signature.data.length
  /-- The linked dispatcher can still recover the correct return PC. -/
  link : readLE e.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760

variable {z p q r e : State} {scratch temp : Memory}

/-- All caller locals beyond the four spill words and all prior heap
objects keep their original contents through both services. -/
theorem ClassAnswer.read (answer : ClassAnswer temp q p)
    (call : ClassifyCall v q) (fresh : FreshIssue scratch r v)
    {x : Word} {n : Nat} (lo : (checkSigSP + 40).toNat ≤ x.toNat)
    (hi : x.toNat + n ≤ issuePtr.toNat) :
    readLE p.mem x n = readLE r.mem x n := by
  have low : checkSigSP.toNat ≤ x.toNat := le_trans (by decide) lo
  have gap : DisjointRead 0x7000 (issueScratch + 40) x n :=
    separate (by decide) (hi.trans (by decide)) (.inl lo)
  rw [answer.frame _ _ gap, call.mem, fresh.caller.2.2.2.read (issueCaller low hi)]

/-- The caller tests the negative classification and then the actual
error tag. It reaches the common test with zero and its saved arguments. -/
theorem ClassAnswer.skip (answer : ClassAnswer temp q p)
    (call : ClassifyCall v q) (fresh : FreshIssue scratch r v)
    (issue : IssueCall z r)
    (tag : readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase)
    (link : readLE z.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760)
    (vm : readLE z.mem (checkSigSP + 1096) 8 = window 0)
    (len : readLE z.mem (checkSigSP + 360) 8 = word signature.data.length) :
    ∃ e, Skipped signature p e := by
  have code := call.code.after answer.kept
  have exit := answer.site.1.trans call.site.2.1
  have pc := answer.read call fresh (x := checkSigSP + 384) (n := 8)
    (by decide) (by decide)
  have error := pc.trans tag
  obtain ⟨e, trace, stop, bit, top, g, n, actual, receiver, mem⟩ :=
    skipSigVerifier code.handler.1 code.handler.2.1 (readable (by decide))
      (by decide) answer.site.2.1 answer.site.2.2.2 (by rw [error]; decide)
  rw [← exit] at trace
  refine ⟨e, trace, stop, mem, ⟨top, g.trans answer.site.2.2.1⟩,
    ⟨bit, actual.trans error⟩, ⟨receiver.trans ?_, n.trans ?_⟩, ?_⟩
  · rw [answer.read call fresh (by decide) (by decide), issue.2, savedIssue_read _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), vm]
  · rw [answer.read call fresh (by decide) (by decide), issue.2, savedIssue_read _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), len]
  rw [mem, answer.link, call.mem, fresh.caller.2.2.2.read (issueCaller (by decide) (by decide)),
    issue.2, savedIssue_read _ _ _ _
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), link]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
