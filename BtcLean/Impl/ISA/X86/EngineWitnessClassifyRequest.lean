import BtcLean.Impl.ISA.X86.EngineWitnessIssueReply
import BtcLean.Impl.ISA.X86.EngineWitnessRouteInputs
import BtcLean.Impl.ISA.X86.ExecuteClassifyCall

/-!
  # The x86-64 classifier request

  Checked claims:
  * The linked classifier receives the actual saved error and allocation.
  * The call and both prior service and parser paths retain the descriptors.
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

/-- The classifier receives the two existing error words, a pointer
descriptor and the fresh zeroed target through the measured CALL. -/
structure ClassifyCall (a c : State) : Prop where
  /-- The path starts at the actual allocator return. -/
  trace : CheckedTrace permissions a c
  /-- Argument reloads change no bytes before the call pushes the link. -/
  mem : c.mem = storeLE 8 a.mem issueSP (btcdAMD64OpcodeCheckSigBase + 2277)
  /-- The real callee is reached with a readable continuation. -/
  site : c.pc = btcdAMD64ErrorsAsBase ∧
    readLE c.mem (c.regs 4) 8 = btcdAMD64OpcodeCheckSigBase + 2277 ∧
    c.regs 4 = issueSP ∧ c.regs 14 = 0x6000
  /-- The caller's frame and zero register survive the setup. -/
  abi : c.regs 5 = a.regs 5 ∧ c.fsBase = a.fsBase ∧
    c.regs 46 = a.regs 46 ∧ c.regs 47 = a.regs 47
  /-- The linked classifier sees the pinned operands. -/
  args : c.regs 0 = btcdAMD64ErrorStringITabBase ∧ c.regs 3 = btcdAMD64ECDSAParseErrorBase ∧
    c.regs 1 = btcdAMD64ScriptErrorPointerTypeBase ∧ c.regs 7 = issuePtr
  /-- The pointer comes from the allocator and names the new zeroed object. -/
  target : c.regs 7 = a.regs 0 ∧ Span (fun x => c.mem x = 0) (c.regs 7) 24
  /-- The source still includes its entire 44-byte message. -/
  source : ParseIssue c.mem
  /-- The goroutine retains the original guard. -/
  guard : readLE c.mem (c.regs 14 + 16) 8 = 0x7000
  /-- The method, interface tables and type descriptors remain mapped. -/
  code : RouteCode c.mem

/-- The pushed continuation avoids all the protected input and text ranges. -/
theorem classifyKept {a c : State}
    (mem : c.mem = storeLE 8 a.mem issueSP (btcdAMD64OpcodeCheckSigBase + 2277)) :
    Core.Heap.Preserved live old 296 a.mem c.mem := by
  rw [mem]
  exact fun _ _ span gap => (outside (by decide) (by decide) span gap).read_store _ _

/-- The checked call passes the saved arguments and the actual
allocation result to the classifier. -/
theorem FreshIssue.classify (fresh : FreshIssue scratch r a) (route : Routed q r)
    (link : readLE r.mem issueSP 8 = btcdAMD64OpcodeCheckSigBase + 2245)
    (tag : readLE r.mem (issueSP + 384) 8 = btcdAMD64ErrorStringITabBase)
    (obj : readLE r.mem (issueSP + 728) 8 = btcdAMD64ECDSAParseErrorBase)
    (guard : readLE r.mem (0x6000 + 16) 8 = 0x7000)
    (data : Segment.Installed m verifierData)
    (kept : Core.Heap.Preserved live old 296 m r.mem) :
    ∃ c, ClassifyCall a c := by
  obtain ⟨exit, top, _, thread, _, _, _, hold⟩ := fresh.caller
  have next := route.code.after (issueExternal hold)
  have pc : a.pc = btcdAMD64OpcodeCheckSigBase + 2245 := exit.trans (by rw [route.stack.1, link])
  obtain ⟨_, c, trace, entry, mem, stack, bp, gp, fs, lo, hi, src, ptr, typ, dst⟩ :=
    callErrorsAs (f := a.flags) (fs := a.fsBase) next.handler.1 next.handler.2.1
      (readable (by decide)) (writable (by decide) (by decide))
      (top.trans (congrArg (· + 8) route.stack.1))
  rw [← pc] at trace
  have g := gp.trans (thread.trans route.stack.2.2.1)
  have saved := classifyKept mem
  have after := (issueExternal hold).trans saved
  refine ⟨c, trace, mem, ⟨entry, by rw [mem, stack, readLE_store64], stack, g⟩,
    ⟨bp, fs, lo, hi⟩, ⟨src.trans ?_, ptr.trans ?_, typ, dst.trans fresh.ptr⟩,
    ⟨dst, ?_⟩, parseIssue data (kept.trans after), ?_, next.after saved⟩
  · exact (hold.read (issueCaller (by decide) (by decide))).trans tag
  · exact (hold.read (issueCaller (by decide) (by decide))).trans obj
  · rw [dst]
    have frame : Framed a.mem c.mem issueSP 8 := by
      rw [mem]
      exact fun _ _ gap => gap.read_store _ _
    have gap : DisjointRead issueSP 8 (a.regs 0) 24 := by
      rw [fresh.ptr]
      exact separate (by decide) (by decide) (by decide)
    exact ⟨fresh.zero.1, fun j hj => (frame.byte gap hj).trans (fresh.zero.2 j hj)⟩
  rw [g]
  exact (after _ _ (low (by decide)) (separate (by decide) (by decide) (by decide))).trans guard

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
