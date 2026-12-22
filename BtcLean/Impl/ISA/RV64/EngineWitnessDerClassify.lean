import BtcLean.Impl.ISA.RV64.EngineWitnessDerIssue
import BtcLean.Impl.ISA.RV64.EngineWitnessClassifyReply

/-!
  # The RV64 errors.As call on a DER error

  The allocation target and the boxed source are distinct. The handler
  passes the script-error interface and the fresh target to errors.As
  without changing either object.

  Checked claims:
  * All four classifier arguments come from this activation.
  * The two pinned type words are equal on this branch.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)

variable {fault : DerFailure} {d q r c : State} {scratch : Memory}

/-- The classifier call consumes the concrete script error and the
actual new allocation, with both types loaded from the pinned image. -/
structure DerClassify (fault : DerFailure) (v c : State) : Prop where
  /-- Checked instructions start at the allocator's return. -/
  trace : CheckedTrace permissions v c
  /-- The argument reloads preserve both objects. -/
  memory : c.mem = v.mem
  /-- The actual linked call passes the handler stack and goroutine. -/
  site : c.pc = btcdRV64ErrorsAsBase ∧
    c.regs 1 = btcdRV64OpcodeCheckSigBase + 2016 ∧
    c.regs 2 = checkSigSP ∧ c.regs 27 = 0x6000
  /-- Both interfaces supply their actual address and type. -/
  args : c.regs 10 = btcdRV64ErrorITabBase ∧ c.regs 11 = window 5 ∧
    c.regs 12 = btcdRV64ScriptErrorPointerTypeBase ∧ c.regs 13 = issuePtr
  /-- The newly allocated target is still empty. -/
  target : c.regs 13 = v.regs 10 ∧ Span (fun x => c.mem x = 0) (c.regs 13) 24
  /-- The source is the caller's 24-byte conversion result. -/
  source : ErrorAt c.mem (c.regs 11) (word fault.code) fault.message.1 fault.message.2.2
  /-- The current thread guard is still readable. -/
  guard : readLE c.mem (c.regs 27 + 16) 8 = 0x7000
  /-- The classifier and its descriptor images remain installed. -/
  code : RouteCode c.mem

/-- The linked argument reloads pass both saved error words and the
freshly allocated target, retaining the guard and the original box. -/
theorem DerIssue.classify (issue : DerIssue fault q r)
    (fresh : FreshIssue scratch r v) : ∃ c, DerClassify fault v c := by
  obtain ⟨_, link, sp, g, _⟩ := issue.issue.1
  obtain ⟨exit, top, thread, hold⟩ := fresh.caller
  have next := issue.route.code.after (issueExternal hold)
  obtain ⟨c, trace, pc, ret, stack, gp, src, ptr, typ, dst, mem⟩ :=
    callErrorsAs next.handler.1 next.handler.2.1 next.classJump.1 next.classJump.2.1
      (readable (by decide)) (by decide) (top.trans sp)
  rw [← link, ← exit] at trace
  have goroutine := gp.trans (thread.trans g)
  have tag := src.trans ((hold.read (issueCaller (by decide) (by decide))).trans issue.tag)
  have obj := ptr.trans ((hold.read (issueCaller (by decide) (by decide))).trans issue.object)
  have fields : ErrorAt v.mem (window 5) (word fault.code) fault.message.1
      fault.message.2.2 := by
    unfold ErrorAt
    rw [hold.read (issueCaller (by decide) (by decide)),
      hold.read (issueCaller (by decide) (by decide)),
      hold.read (issueCaller (by decide) (by decide))]
    exact issue.fields
  refine ⟨c, trace, mem, ⟨pc, ret, stack, goroutine⟩, ⟨tag, obj, typ, dst.trans fresh.ptr⟩,
    ⟨dst, ?_⟩, ?_, ?_, mem.symm ▸ next⟩
  · rw [mem, dst]
    exact fresh.zero
  · rw [mem, obj]
    exact fields
  rw [mem, goroutine]
  exact (issueExternal hold _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans issue.guard

/-- The source table and pointer element identify the same pinned
script-error type, so the explicit service comparison returns one. -/
theorem DerClassify.bit (call : DerClassify fault v c) : classBit c = 1 := by
  rw [classBit, call.args.1, call.args.2.2.1, call.code.info.concrete, call.code.info.element,
    ite_eq_left rfl]

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
