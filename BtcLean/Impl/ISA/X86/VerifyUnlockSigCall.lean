import BtcLean.Impl.ISA.X86.VerifyUnlockSigMemory

/-!
  # The x86-64 CHECKSIG helper entry

  The caller has completed its last stack write. Its original signature
  and public key are still in the two occupied slots. This boundary
  identifies the checker pointer loaded from the interpreter frame.
  It does not assign that pointer a virtual method or a transaction.

  Checked claims:
  * The checked call sets all ten helper arguments and the return link.
  * The original data and helper image remain available on arrival.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real EvalChecksig entry, with the stack arguments read back
at their actual addresses above the incoming return link. -/
structure AtSigCall (hash signature key : List UInt8) (array ptr address : Word)
    (v u entry t : State) : Prop where
  /-- The matched comparison precedes this call. -/
  start : AtCheckSig hash signature key array ptr address v u entry
  /-- No service calls intervene between the handler and the helper. -/
  trace : CheckedTrace permissions entry t
  /-- The target is the pinned Core method. -/
  pc : t.pc = coreAMD64EvalCheckSigBase
  /-- Its complete linked text is mapped. -/
  image : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig t.mem
  /-- The helper's text can be executed. -/
  exec : UserSpan permissions.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size
  /-- The exact seven writes determine memory. -/
  mem : t.mem = Eval.CheckSig.atCall entry.mem sp array
  /-- Both earlier return frames survive. -/
  caller : Caller t.mem
  /-- The script bytes and external data have not changed. -/
  source : Source hash t.mem
  /-- Both original items remain in the main stack. -/
  stack : MainStack permissions live t.mem sp array 4 [(ptr, signature), (address, key)]
  /-- The thread base is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- The caller frame and locking object remain in their registers. -/
  frame : t.regs 5 = sp + 1840 ∧ t.regs 12 = registers 6
  /-- The stack pointer is at the link. -/
  top : t.regs 4 = sp - 40
  /-- The first two arguments refer to the original vector headers. -/
  vectors : t.regs 7 = array ∧ t.regs 6 = array + 24
  /-- The current code range ends at the exhausted locking-script cursor. -/
  script : t.regs 2 = readLE entry.mem (sp + 88) 8 ∧ t.regs 1 = data + 25
  /-- R8 addresses the execution data named by the interpreter. -/
  context : t.regs 8 = readLE entry.mem (sp + 80) 8
  /-- R9 receives the zero-extended flags word. -/
  flags : t.regs 9 = ((readLE entry.mem (sp + 104) 4).truncate 32).zeroExtend 64
  /-- The link points to the instruction after the call. -/
  link : readLE t.mem (t.regs 4) 8 = coreAMD64EvalScriptBase + 13704
  /-- The checker is the first argument above the saved link. -/
  checker : readLE t.mem (t.regs 4 + 8) 8 = readLE entry.mem (sp + 72) 8
  /-- The base script uses version zero. -/
  version : readLE t.mem (t.regs 4 + 16) 8 = 0
  /-- Status goes to the caller's original error pointer. -/
  status : readLE t.mem (t.regs 4 + 24) 8 = registers 9
  /-- The Boolean result pointer and its initial value agree. -/
  result : readLE t.mem (t.regs 4 + 32) 8 = sp + 178 ∧ readLE t.mem (sp + 178) 1 = 1

/-- The real two-item stack and the checked handler supply all
arguments at the mapped EvalChecksig entry. -/
theorem AtCheckSig.invoke
    (h : AtCheckSig hash signature key array ptr address v u entry)
    (size : hash.length = 20) :
    ∃ t, AtSigCall hash signature key array ptr address v u entry t := by
  obtain ⟨_, _, _, _, _, dispatched⟩ := h.via
  obtain ⟨rsp, rbp, obj⟩ := dispatched.regs
  have run := Eval.CheckSig.request (f := entry.flags) (fs := entry.fsBase) h.image
    (executable (by decide) (by decide +kernel)) rsp rbp (readable (by decide))
    (writable (by decide) (by decide)) (writable (by decide) (by decide))
    h.fields.main (readable (by decide)) dispatched.stack.header
  rw [← h.pc] at run
  obtain ⟨_, t, trace, pc, mem, fs, top, frame, script, first, second, start, last,
    context, flags⟩ := run
  have step : CheckedTrace permissions entry t := trace
  have src : Source hash t.mem := mem.symm ▸ h.source.sigCall array
  refine ⟨t, h, step, pc, src.checkSigCode size, executable (by decide) (by decide +kernel),
    mem, ?_, src, ?_, fs.trans dispatched.tls, step.direction.trans h.direction,
    ⟨frame, script.trans obj⟩, top, ⟨first, second⟩, ⟨start, last.trans h.fields.last⟩,
    context, flags, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem]
    exact h.caller.after (sigCallReads entry.mem array)
  · rw [mem]
    exact sigCallStack dispatched.stack
  all_goals rw [mem, top]
  all_goals obtain ⟨link, checker, version, status, addr, val⟩ :=
    Eval.CheckSig.arguments entry.mem sp array
  · exact link
  · exact checker
  · rw [Eval.CheckSig.versionWord, h.fields.version] at version
    exact version
  · exact status.trans h.fields.status
  exact ⟨addr, val⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
