import BtcLean.Impl.ISA.X86.EngineWitnessSigLocals

/-!
  # The original engine at the x86-64 CHECKSIG result test

  Checked claims:
  * The same engine has an empty main stack after the pops.
  * The failed parser and classifier preserve the caller's frame,
    saved link, flags, witness state and executable images.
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


/-- At the common test the caller still has its original frame
and engine. Only the main stack depth changed inside the engine. -/
structure SigOrigin (s e : State) (bits : Word := 0) : Prop where
  /-- The caller and its engine retain their fixed words. -/
  higher : EqualKept s.mem e.mem
  /-- The two pops leave zero active slots. -/
  header : SliceAt e.mem (window 0 + 288) (window 2) 0 1003
  /-- The Taproot context is absent and the verification flags are unchanged. -/
  policy : readLE e.mem (window 0 + 424) 8 = 0 ∧ readLE e.mem (window 0) 4 = bits
  /-- The saved base pointer belongs to the original caller. -/
  saved : readLE e.mem (resultSP + 1048) 8 = s.regs 5
  /-- The thread base and two halves of the Go zero register are intact. -/
  abi : e.fsBase = s.fsBase ∧ e.regs 46 = 0 ∧ e.regs 47 = 0

/-- The verifier's entire private frame and the depth field are
outside the caller's original protected bytes. -/
theorem EqualKept.kept (keep : EqualKept m heap) :
    Core.Heap.Preserved live old 296 m heap := by
  intro x n held gap
  exact keep _ _ (held.mono fun _ h => h.1.trans_le (by decide : 0x4000000 ≤ (window 2).toNat))
    (outside (by decide) (by decide) held gap)
    (((allocate (fun _ (h : live _) => h.1.trans_le (by decide : 0x4000000 ≤ (window 0).toNat))
      (by decide : 0 ≤ 6) (by decide : 440 ≤ 0x10000)).apart
      held).storeField 296 8 (by decide))

/-- The original frame and register arguments survive all the
checked calls and the two independently chosen service frames. -/
theorem Skipped.originWith {bits : Word} (skip : Skipped signature p e)
    (answer : ClassAnswer temp c p)
    (site : ClassifyCall a c) (fresh : FreshIssue scratch r a)
    (issue : IssueCall q r)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (verifier : ∃ t, CheckSigPopped m sig signature key s t ∧
      BaseCall permissions checkFrame (window 0) t v)
    (parser : ParserPath v out)
    (policy : readLE out.mem (window 0 + 424) 8 = 0 ∧ readLE out.mem (window 0) 4 = bits)
    (call : CheckSigCall m sig h signature key z s) : SigOrigin s e bits := by
  obtain ⟨t, pops, base⟩ := id verifier
  have first := SigLocals.frame (baseFrame base) (by decide) (by decide)
  have next := first.trans (.frame parser.2.2 (by decide) (by decide))
  have saved := skip.locals answer site fresh
  have restored := SigLocals.frame (built.through back choice run) (by decide) (by decide)
  have moved := restored.trans (.frame copy.frame (by decide) (by decide))
  have post := (moved.trans (.frame route.frame (by decide) (by decide))).trans saved
  have held := next.trans post
  have higher : EqualKept s.mem e.mem := fun x n span gap depth =>
    (held _ _ span gap).trans (pops.path.keep
      (gap.storeField (checkFrame.toNat - 0x7000) 1400 (by decide)) depth)
  have bp := (copy.linksWith built back choice run verifier parser call).2.2.1
  obtain ⟨_, _, _, _, _, _, _, head, _⟩ := id call
  refine ⟨higher, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (higher _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head.1
  · exact (held _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans pops.empty.2
  · exact (higher _ _ (priorSpan (by decide)) (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans head.2.2
  · exact (post _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans policy.1
  · exact (post _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide))).trans policy.2
  · rw [skip.mem, answer.saved site fresh issue (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), bp]
  obtain ⟨_, _, _, _, _, _, tls, _, _, second⟩ := pops.path
  obtain ⟨_, _, _, _, fs, lo, hi, _⟩ := fresh.caller
  refine ⟨?_, ?_, ?_⟩
  · rw [skip.abi.2.1, answer.abi.2.1, site.abi.2.1, fs, route.stack.2.2.2.1,
      copy.stack.2.2.2.1, built.abi.2.1, back.abi.2.1, parser.2.1.2.1, base.frame.2.2.2.1,
      second.2.2.2.2.2.1, tls]
  · rw [skip.abi.2.2.1, answer.abi.2.2.1, site.abi.2.2.1, lo, route.stack.2.2.2.2.1]
  rw [skip.abi.2.2.2, answer.abi.2.2.2, site.abi.2.2.2, hi, route.stack.2.2.2.2.2]

/-- The original clear-flag entry supplies both engine fields at the failed test. -/
theorem Skipped.origin (skip : Skipped signature p e) (answer : ClassAnswer temp c p)
    (site : ClassifyCall a c) (fresh : FreshIssue scratch r a)
    (issue : IssueCall q r)
    (route : Routed q r) (copy : Copied signature d q) (built : Constructed b d)
    (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (call : CheckSigCall m sig h signature key z s) : SigOrigin s e :=
  skip.originWith answer site fresh issue route copy built back choice run
    entry.context.call.path entry.path ⟨entry.fixed.legacy.2.2, entry.fixed.legacy.2.1⟩ call

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
