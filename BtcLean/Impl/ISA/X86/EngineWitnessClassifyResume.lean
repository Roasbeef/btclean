import BtcLean.Impl.ISA.X86.EngineWitnessClassifyEffect

/-!
  # CHECKSIG skips the verifier after a failed parse

  Checked claims:
  * The reached classifier returns through the saved link.
  * The non-nil tag leads to zero with both arguments reloaded.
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

/-- The negative result at the common Boolean test, with both saved
arguments reloaded and the enclosing return link still present. -/
structure Skipped (signature : Script.Token) (p e : State) : Prop where
  /-- The path begins at the return from errors.As. -/
  trace : CheckedTrace permissions p e
  /-- Both verification outcomes test the low byte at this site. -/
  pc : e.pc = btcdAMD64OpcodeCheckSigBase + 2347
  /-- The reloads and the skip do not write memory. -/
  mem : e.mem = p.mem
  /-- The stack pointer and thread return to the caller. -/
  top : e.regs 4 = resultSP ∧ e.regs 14 = 0x6000
  /-- Both frame and Go zero register survive the branch. -/
  abi : e.regs 5 = p.regs 5 ∧ e.fsBase = p.fsBase ∧
    e.regs 46 = p.regs 46 ∧ e.regs 47 = p.regs 47
  /-- The caller sets the actual zero bit and retains the non-nil tag. -/
  result : e.regs 0 = 0 ∧ e.regs 2 = btcdAMD64ErrorStringITabBase
  /-- Both reloads consume the saved receiver and signature length. -/
  args : e.regs 9 = window 0 ∧ e.regs 3 = word signature.data.length
  /-- The linked dispatcher can still recover its continuation. -/
  link : readLE e.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543

/-- Above the argument slots, and before the fresh allocation, both
service responses and the intervening call preserve the caller's bytes. -/
theorem ClassAnswer.read (answer : ClassAnswer temp c p)
    (call : ClassifyCall a c) (fresh : FreshIssue scratch r a)
    {x : Word} {n : Nat} (lo : (issueSP + 40).toNat ≤ x.toNat)
    (hi : x.toNat + n ≤ issuePtr.toNat) :
    readLE p.mem x n = readLE r.mem x n := by
  have lower : issueSP.toNat ≤ x.toNat := le_trans (by decide) lo
  have gap : DisjointRead 0x7000 (issueScratch + 40) x n :=
    separate (by decide) (hi.trans (by decide)) (.inl lo)
  have saved : DisjointRead issueSP 8 x n :=
    separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo))
  have hold := fresh.caller.2.2.2.2.2.2.2
  rw [answer.frame _ _ gap, call.mem, saved.read_store, hold.read (issueCaller lower hi)]

/-- The same reads pass through CHECKSIG's two saved interface
words when neither word overlaps the protected bytes. -/
theorem ClassAnswer.saved (answer : ClassAnswer temp c p)
    (call : ClassifyCall a c) (fresh : FreshIssue scratch r a) (issue : IssueCall q r)
    {x : Word} {n : Nat} (lo : (issueSP + 40).toNat ≤ x.toNat)
    (hi : x.toNat + n ≤ issuePtr.toNat) (tag : DisjointRead (issueSP + 384) 8 x n)
    (obj : DisjointRead (issueSP + 728) 8 x n) :
    readLE p.mem x n = readLE q.mem x n := by
  have saved : DisjointRead issueSP 8 x n :=
    separate (by decide) (hi.trans (by decide)) (.inl (le_trans (by decide) lo))
  rw [answer.read call fresh lo hi, issue.2.2, savedIssue, saved.read_store,
    obj.read_store, tag.read_store]

/-- The caller tests the classifier result and its own saved error.
The non-nil tag bypasses the verifier and produces zero. -/
theorem ClassAnswer.skip (answer : ClassAnswer temp c p)
    (call : ClassifyCall a c) (fresh : FreshIssue scratch r a) (issue : IssueCall q r)
    (tag : readLE r.mem (issueSP + 384) 8 = btcdAMD64ErrorStringITabBase)
    (link : readLE q.mem (resultSP + 1056) 8 = btcdAMD64DispatchOpcodeBase + 2543)
    (vm : readLE q.mem (resultSP + 1096) 8 = window 0)
    (len : readLE q.mem (resultSP + 352) 8 = word signature.data.length) :
    ∃ e, Skipped signature p e := by
  have code := call.code.after answer.kept
  have exit := answer.site.1.trans call.site.2.1
  have error : readLE p.mem (resultSP + 376) 8 = btcdAMD64ErrorStringITabBase :=
    (answer.read call fresh (x := issueSP + 384) (by decide) (by decide)).trans tag
  obtain ⟨_, e, trace, pc, mem, top, bp, g, fs, lo, hi, bit, actual, length, receiver⟩ :=
    skipSigVerifier (f := p.flags) (fs := p.fsBase) code.handler.1 code.handler.2.1
      (readable (by decide)) answer.site.2.1 answer.site.2.2.2 (by rw [error]; decide)
  rw [← exit] at trace
  refine ⟨e, trace, pc, mem, ⟨top, g.trans answer.site.2.2.1⟩, ⟨bp, fs, lo, hi⟩,
    ⟨bit, actual.trans error⟩, ⟨receiver.trans ?_, length.trans ?_⟩, ?_⟩
  · rw [answer.saved call fresh issue (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), vm]
  · rw [answer.saved call fresh issue (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), len]
  rw [mem, answer.saved call fresh issue (by decide) (by decide)
    (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)), link]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
