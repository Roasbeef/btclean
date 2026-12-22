import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigFrame

/-!
  # The exact flagged EvalChecksig arguments

  The interpreter has consumed all 25 locking bytes. Its
  CHECKSIG call takes the signature and public key from the
  original active vector and the flags from the caller spill.

  Checked claims:
  * The helper receives the full flag word and the original checker pointer.
  * The script range, execution record, status and result pointers match the caller.
  * Both saved frames and the optional P2SH copy survive the seven stores.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature key : List UInt8} {address : Word}
  {result entry : State}

variable {checked : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The real EvalChecksig entry, with the stack arguments read back
at their actual addresses above the incoming return link. -/
structure SigInvocation (flags : Script.Flags) (hash signature key : List UInt8)
    (ptr address : Word) (s checked entry t : State) : Prop where
  /-- The matched comparison precedes this call. -/
  start : SigDispatched flags hash signature key ptr address s checked entry
  /-- No service calls intervene between the handler and the helper. -/
  trace : CheckedTrace permissions entry t
  /-- The target is the pinned Core method. -/
  pc : t.pc = coreAMD64EvalCheckSigBase
  /-- Its complete linked text is mapped. -/
  image : Mapped coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig t.mem
  /-- The helper's text can be executed. -/
  exec : UserSpan permissions.executable coreAMD64EvalCheckSigBase coreAMD64EvalCheckSig.size
  /-- The exact seven writes determine memory. -/
  mem : t.mem = Eval.CheckSig.atCall entry.mem sp (Core.SequencePool.headers 4)
  /-- Both earlier return frames survive. -/
  caller : Original flags signature key s t.mem
  /-- The script bytes and external data have not changed. -/
  source : Source hash t.mem
  /-- Both original items remain in the main stack. -/
  stack : MainStack permissions live t.mem sp (Core.SequencePool.headers 4) 4
    [(ptr, signature), (address, key)]
  /-- The thread base is unchanged. -/
  tls : t.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : t.directionFlag = false
  /-- The caller frame and locking object remain in their registers. -/
  frame : t.regs 5 = sp + 1840 ∧ t.regs 12 = registers 6
  /-- The stack pointer is at the link. -/
  top : t.regs 4 = sp - 40
  /-- The first two arguments refer to the original vector headers. -/
  vectors : t.regs 7 = Core.SequencePool.headers 4 ∧ t.regs 6 = Core.SequencePool.headers 4 + 24
  /-- The current code range ends at the exhausted locking-script cursor. -/
  script : t.regs 2 = data ∧ t.regs 1 = data + 25
  /-- R8 addresses the execution data named by the interpreter. -/
  context : t.regs 8 = sp + 2304
  /-- R9 receives the zero-extended flags word. -/
  mask : t.regs 9 = (Spend.coreFlagWord flags).zeroExtend 64
  /-- The link points to the instruction after the call. -/
  link : readLE t.mem (t.regs 4) 8 = coreAMD64EvalScriptBase + 13704
  /-- The checker is the first argument above the saved link. -/
  checker : readLE t.mem (t.regs 4 + 8) 8 = registers 8
  /-- The base script uses version zero. -/
  version : readLE t.mem (t.regs 4 + 16) 8 = 0
  /-- Status goes to the caller's original error pointer. -/
  status : readLE t.mem (t.regs 4 + 24) 8 = registers 9
  /-- The Boolean result pointer and its initial value agree. -/
  result : readLE t.mem (t.regs 4 + 32) 8 = sp + 178 ∧ readLE t.mem (sp + 178) 1 = 1

/-- The real two-item stack and the checked handler supply all
arguments at the mapped EvalChecksig entry. -/
theorem SigDispatched.invoke
    (h : SigDispatched flags hash signature key ptr address s checked entry)
    (size : hash.length = 20) :
    ∃ t, SigInvocation flags hash signature key ptr address s checked entry t := by
  obtain ⟨_, _, _, dispatched⟩ := h.via
  obtain ⟨rsp, rbp, obj⟩ := dispatched.regs
  have run := Eval.CheckSig.request (f := entry.flags) (fs := entry.fsBase) h.image
    (executable (by decide) (by decide +kernel)) rsp rbp (readable (by decide))
    (writable (by decide) (by decide)) (writable (by decide) (by decide))
    h.fields.main (readable (by decide)) dispatched.stack.header
  rw [← dispatched.pc] at run
  obtain ⟨_, t, trace, pc, mem, fs, top, frame, script, first, second, start, last,
    context, mask⟩ := run
  have step : CheckedTrace permissions entry t := trace
  have src : Source hash t.mem := mem.symm ▸ h.source.sigCall (Core.SequencePool.headers 4)
  obtain ⟨checkerAt, record, origin, _⟩ := h.caller.inputs
  obtain ⟨_, _, _, _, _, _, _, _, checkerReg, _, recordReg, _⟩ := h.caller.caller.1
  refine ⟨t, h, step, pc, src.checkSigCode size, executable (by decide) (by decide +kernel),
    mem, ?_, src, ?_, fs.trans dispatched.tls, step.direction.trans h.direction,
    ⟨frame, script.trans obj⟩, top, ⟨first, second⟩, ⟨start.trans origin, last.trans h.fields.last⟩,
    context.trans (record.trans recordReg), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem]
    exact h.caller.sigCall _
  · rw [mem]
    exact sigCallStack dispatched.stack
  · rw [mask, h.caller.flagsWord]
  all_goals rw [mem, top]
  all_goals obtain ⟨link, checker, version, status, addr, val⟩ :=
    Eval.CheckSig.arguments entry.mem sp (Core.SequencePool.headers 4)
  · exact link
  · exact checker.trans (checkerAt.trans checkerReg)
  · rw [Eval.CheckSig.versionWord, h.fields.version] at version
    exact version
  · exact status.trans h.fields.status
  exact ⟨addr, val⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
