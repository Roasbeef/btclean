import BtcLean.Impl.ISA.RV64.EngineWitnessIssueReply

/-!
  # The pinned RV64 errors.As request

  Checked claims:
  * The caller reaches the real trampoline after the allocator response.
  * The request passes the errorString object, pointer type and zeroed target.
  * The caller's stack guard and every linked image remain available.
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

/-- The actual errors.As entry and its precisely typed operands. -/
structure ClassifyCall (v q : State) : Prop where
  /-- The checked path begins at the allocator's return. -/
  trace : CheckedTrace permissions v q
  /-- The argument reloads and trampoline do not change memory. -/
  mem : q.mem = v.mem
  /-- The linked classifier receives the caller's stack and goroutine. -/
  site : q.pc = btcdRV64ErrorsAsBase ∧ q.regs 1 = btcdRV64OpcodeCheckSigBase + 2016 ∧
    q.regs 2 = checkSigSP ∧ q.regs 27 = 0x6000
  /-- The source and target arguments name the pinned values. -/
  args : q.regs 10 = btcdRV64ErrorStringITabBase ∧
    q.regs 11 = btcdRV64ECDSAParseErrorBase ∧ q.regs 12 = btcdRV64ScriptErrorPointerTypeBase ∧
    q.regs 13 = issuePtr
  /-- The target is the allocator's actual result. -/
  target : q.regs 13 = v.regs 10 ∧ Span (fun x => q.mem x = 0) (q.regs 13) 24
  /-- The source still contains all 44 original bytes. -/
  source : ParseIssue q.mem
  /-- The guard at the active goroutine has not changed. -/
  guard : readLE q.mem (q.regs 27 + 16) 8 = 0x7000
  /-- Both concrete types and the classifier itself are still linked. -/
  code : RouteCode q.mem

variable {z r q : State} {scratch : Memory}

/-- The saved interface and newly allocated pointer pass through the
measured trampoline without changing the source or target. -/
theorem FreshIssue.classify (fresh : FreshIssue scratch r v)
    (call : IssueCall z r) (code : RouteCode r.mem)
    (tag : readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase)
    (obj : readLE r.mem (checkSigSP + 728) 8 = btcdRV64ECDSAParseErrorBase)
    (guard : readLE r.mem (0x6000 + 16) 8 = 0x7000)
    (data : Segment.Installed m verifierData)
    (kept : Core.Heap.Preserved live old 296 m r.mem) :
    ∃ q, ClassifyCall v q := by
  obtain ⟨_, link, sp, g, _⟩ := call.1
  obtain ⟨exit, top, thread, hold⟩ := fresh.caller
  have next := code.after (issueExternal hold)
  obtain ⟨q, trace, pc, ret, stack, gp, src, ptr, typ, dst, mem⟩ :=
    callErrorsAs next.handler.1 next.handler.2.1 next.classJump.1 next.classJump.2.1
      (readable (by decide)) (by decide) (top.trans sp)
  rw [← link, ← exit] at trace
  have goroutine := gp.trans (thread.trans g)
  refine ⟨q, trace, mem, ⟨pc, ret, stack, goroutine⟩,
    ⟨src.trans ?_, ptr.trans ?_, typ, dst.trans fresh.ptr⟩, ⟨dst, ?_⟩, ?_, ?_, mem.symm ▸ next⟩
  · exact (hold.read (issueCaller (by decide) (by decide))).trans tag
  · exact (hold.read (issueCaller (by decide) (by decide))).trans obj
  · rw [mem, dst]
    exact fresh.zero
  · rw [mem]
    exact parseIssue data (kept.trans (issueExternal hold))
  rw [mem, goroutine]
  exact (issueExternal hold _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans guard

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
