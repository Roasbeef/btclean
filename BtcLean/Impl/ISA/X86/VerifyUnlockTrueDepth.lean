import BtcLean.Impl.ISA.X86.VerifyUnlockTrueControl
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerDepth

/-!
  # The x86-64 interpreter accepts the one-item stack

  The charged opcodes and retained reader are shared with the empty
  result path. The main stack now owns a real byte.

  Checked claims:
  * The reader's 20-byte allocation misses both the array and the result byte.
  * The checked depth test accepts a single owned item and an empty alternate stack.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SequencePool (payload reader headers)
open Core.StackItems (withRegion withItems Items)
open StackCopy (DataAllocation)
open Eval.Checker
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z back t d y q req w done alloc next : State} {ok : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)] {copy : CheckerCopy} {deep : Bool}

open Core.SequencePool (signatureBuffer)
variable {fresh : Word} {call result : State}

/-- The verifier still needs the original array and the allocated true byte. -/
def trueLive (array : Word) : Word → Prop :=
  withRegion (withRegion live array 96) (payload 2) 1

/-- The last reader allocation can be deleted without changing the
true result, the original array or either caller. -/
theorem TrueReady.readerSpace
    (h : TrueReady hash signature key ptr address array v u done t alloc copy deep) :
    DataAllocation (trueLive array) permissions (reader 20) 20 := by
  obtain ⟨_, call, _⟩ := h.via
  exact Core.StackItems.extendFresh call.inputs.start.resources.2.2.1
    (separate (by decide) (by decide) (by decide))

/-- The last CHECKSIG succeeded and the linked interpreter passed
its stack limit with the one-byte item still allocated. -/
structure AtTrue (hash signature key : List UInt8) (ptr address array : Word)
    (v u done next : State) (copy : CheckerCopy)
    (deep : Bool := false) : Prop where
  /-- The same helper return led to both releases, the allocation and the depth test. -/
  via : ∃ t alloc, TrueReady hash signature key ptr address array v u done t alloc copy deep ∧
    CheckedTrace permissions alloc next ∧
    next.mem = putTrue alloc.mem array (payload 2) (sp + 1984#64)
  /-- The linked interpreter is at the last ordinal increment. -/
  pc : next.pc = coreAMD64EvalScriptBase + 723
  /-- The thread segment is unchanged. -/
  tls : next.fsBase = 0x6000
  /-- The frame and script registers are restored. -/
  regs : Eval.Live sp (registers 6) next.regs
  /-- The main stack contains just the owned true item. -/
  stack : MainStack permissions live next.mem sp array 4 [(payload 2, [1])]
  /-- The reader can be deleted while retaining that item. -/
  reader : DataAllocation (trueLive array) permissions (reader 20) 20
  /-- The cursor and end-of-script fields are those of the shared exit. -/
  control : FalseControl next.mem
  /-- The locking script and loader remain available. -/
  source : Source hash next.mem deep
  /-- Both incoming return frames are intact. -/
  caller : Caller next.mem

/-- The successful helper return reaches the same final ordinal
increment after the checked push and stack depth test. -/
theorem CheckerExit.depthTrue
    (h : CheckerExit hash signature key ptr address array v u done copy true deep)
    (equal : AtEqualVerify hash signature key ptr address array fresh call result v)
    (size : hash.length = 20) :
    ∃ next, AtTrue hash signature key ptr address array v u done next copy deep := by
  obtain ⟨t, inputs⟩ := h.trueInputs size
  obtain ⟨req, request⟩ := inputs.request size
  obtain ⟨alloc, ready⟩ := request.receive
  obtain ⟨placed, trace, pc, tls, regs, mem⟩ := ready.push size
  have src := h.source.after ready.readAfter.1
  have control := h.readerState equal ready.readAfter
  have stack := ready.stack
  have caller := ready.callerAfter
  rw [← mem] at src control stack caller
  obtain ⟨next, steps, point, seg, liveRegs, keep⟩ :=
    control.depth (src.inputCode size).1 pc regs stack.header
  refine ⟨next, ⟨t, alloc, ready, trace.trans steps, keep.trans mem⟩, point,
    seg.trans tls, liveRegs, ?_, ready.readerSpace, ?_, ?_, ?_⟩
  all_goals rwa [keep]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
