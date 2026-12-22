import BtcLean.Impl.ISA.X86.EngineWitnessDerIssue
import BtcLean.Impl.ISA.X86.EngineWitnessClassifyReply

/-!
  # The x86-64 errors.As call on a DER error

  The allocation target and the boxed source are distinct. The handler
  passes the script-error interface and the fresh target to errors.As
  without changing either object.

  Checked claims:
  * All four classifier arguments come from this activation.
  * The two pinned type words are equal on this branch.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old window separate outside)
open RV64.NewEngine (Loaded)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)
open Btcd.RiscV (storeLE readLE_store64)
open RV64 (Span)
open RV64.EngineWitness (low)

variable {fault : DerFailure} {d q r c : State} {scratch : Memory}

/-- The classifier call consumes the concrete script error and the
actual new allocation, with both types loaded from the pinned image. -/
structure DerClassify (fault : DerFailure) (v c : State) : Prop where
  /-- Checked instructions start at the allocator's return. -/
  trace : CheckedTrace permissions v c
  /-- The argument reloads preserve both objects and push the link. -/
  memory : c.mem = storeLE 8 v.mem issueSP (btcdAMD64OpcodeCheckSigBase + 2277)
  /-- The actual linked call passes the handler stack and goroutine. -/
  site : c.pc = btcdAMD64ErrorsAsBase ∧
    readLE c.mem (c.regs 4) 8 = btcdAMD64OpcodeCheckSigBase + 2277 ∧
    c.regs 4 = issueSP ∧ c.regs 14 = 0x6000
  /-- The saved frame, thread base and XMM15 halves survive the setup. -/
  abi : c.regs 5 = v.regs 5 ∧ c.fsBase = v.fsBase ∧
    c.regs 46 = v.regs 46 ∧ c.regs 47 = v.regs 47
  /-- Both interfaces supply their actual address and type. -/
  args : c.regs 0 = btcdAMD64ErrorITabBase ∧ c.regs 3 = window 5 ∧
    c.regs 1 = btcdAMD64ScriptErrorPointerTypeBase ∧ c.regs 7 = issuePtr
  /-- The newly allocated target is still empty. -/
  target : c.regs 7 = v.regs 0 ∧ Span (fun x => c.mem x = 0) (c.regs 7) 24
  /-- The source is the caller's 24-byte conversion result. -/
  source : ErrorAt c.mem (c.regs 3) (word fault.code) fault.message.2.1 fault.message.2.2
  /-- The current thread guard is still readable. -/
  guard : readLE c.mem (c.regs 14 + 16) 8 = 0x7000
  /-- The classifier and its descriptor images remain installed. -/
  code : RouteCode c.mem

/-- The linked argument reloads pass both saved error words and the
freshly allocated target, retaining the guard and the original box. -/
theorem DerIssue.classify (issue : DerIssue fault q r)
    (fresh : FreshIssue scratch r v) : ∃ c, DerClassify fault v c := by
  obtain ⟨exit, top, _, thread, _, _, _, hold⟩ := fresh.caller
  have next := issue.route.code.after (issueExternal hold)
  have pc : v.pc = btcdAMD64OpcodeCheckSigBase + 2245 :=
    exit.trans (by rw [issue.route.stack.1, issue.link])
  obtain ⟨_, c, trace, entry, mem, stack, bp, gp, fs, lo, hi, src, ptr, typ, dst⟩ :=
    callErrorsAs (f := v.flags) (fs := v.fsBase) next.handler.1 next.handler.2.1
      (readable (by decide)) (writable (by decide) (by decide))
      (top.trans (congrArg (· + 8) issue.route.stack.1))
  rw [← pc] at trace
  have goroutine := gp.trans (thread.trans issue.route.stack.2.2.1)
  have saved := classifyKept mem
  have frame : Framed v.mem c.mem issueSP 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  have tag := src.trans ((hold.read (issueCaller (by decide) (by decide))).trans issue.tag)
  have obj := ptr.trans ((hold.read (issueCaller (by decide) (by decide))).trans issue.object)
  have fields : ErrorAt v.mem (window 5) (word fault.code) fault.message.2.1
      fault.message.2.2 := by
    unfold ErrorAt
    rw [hold.read (issueCaller (by decide) (by decide)),
      hold.read (issueCaller (by decide) (by decide)),
      hold.read (issueCaller (by decide) (by decide))]
    exact issue.fields
  refine ⟨c, trace, mem, ⟨entry, by rw [mem, stack, readLE_store64], stack, goroutine⟩,
    ⟨bp, fs, lo, hi⟩, ⟨tag, obj, typ, dst.trans fresh.ptr⟩, ⟨dst, ?_⟩, ?_, ?_, next.after saved⟩
  · rw [dst]
    have gap : DisjointRead issueSP 8 (v.regs 0) 24 := by
      rw [fresh.ptr]
      exact separate (by decide) (by decide) (by decide)
    exact ⟨fresh.zero.1, fun j hj => (frame.byte gap hj).trans (fresh.zero.2 j hj)⟩
  · rw [obj]
    exact fields.after frame (separate (by decide) (by decide) (by decide))
  rw [goroutine]
  exact ((issueExternal hold).trans saved _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans issue.guard

/-- The source table and pointer element identify the same pinned
script-error type, so the explicit service comparison returns one. -/
theorem DerClassify.bit (call : DerClassify fault v c) : classBit c = 1 := by
  rw [classBit, call.args.1, call.args.2.2.1, call.code.info.concrete, call.code.info.element,
    ite_eq_left rfl]

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
