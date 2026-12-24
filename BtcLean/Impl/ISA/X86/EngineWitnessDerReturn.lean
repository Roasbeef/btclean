import BtcLean.Impl.ISA.X86.EngineWitnessDerReply
import BtcLean.Impl.ISA.X86.ExecuteDerReject

/-!
  # The x86-64 return from a failed DER check

  The call retained its parser return link while preparing and boxing
  the selected error. Each site's epilogue passes the actual interface
  pair back through that link.

  Checked claims:
  * The runtime may use every private stack byte without disturbing
    the parser link or the boxed object.
  * Every checked epilogue returns the error to the same parser.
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
open DerFailure

variable {fault : DerFailure} {c back y : State} {scratch : Memory}

/-- The checker restores the frame pointer that the parser passed in. -/
theorem DerReply.base (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) : readLE back.mem (valueFrame + 40) 8 = u.regs 5 := by
  rw [reply.read _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    reply.box.frame _ _ (separate (by decide) (by decide) (by decide)), run.spills]
  simp (disch := decide) only [encodingWrites, DisjointRead.read_field, Scan.read_eight]

/-- The saved encoding link remains in its original slot after the
runtime reply. -/
theorem DerReply.linkToParserWithFrame (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) (entry : EncodingReturnFrame m t u method) :
    readLE back.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269 := by
  rw [reply.read _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    reply.box.frame _ _ (separate (by decide) (by decide) (by decide)), run.spills]
  simp (disch := decide) only [encodingWrites, DisjointRead.read_field, entry.link]

/-- The return link after the service is the original parser call's link. -/
theorem DerReply.linkToParser (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) (entry : EncodingRequest m flags i signature key t u method) :
    readLE back.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269 := by
  exact reply.linkToParserWithFrame run entry.returnFrame

/-- Every checked segment and the concrete runtime reply belong to a
single invocation of the encoding method. -/
structure DerReturned (fault : DerFailure) (scratch : Memory) (u z c back y : State) : Prop where
  /-- The selected branch comes from the encoding call. -/
  run : DerErrorEntry u z fault
  /-- The conversion response uses that branch's checked call. -/
  reply : DerReply fault scratch z c back
  /-- The checked epilogue starts at the runtime resume point. -/
  ret : Returns permissions back (· = y)
  /-- The parser resumes at its original continuation. -/
  pc : y.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269
  /-- The parser's stack pointer is restored. -/
  stack : y.regs 4 = valueFrame + 56
  /-- The saved caller frame is restored. -/
  base : y.regs 5 = u.regs 5
  /-- The selected goroutine remains live. -/
  thread : y.regs 14 = 0x6000
  /-- The runtime preserves the thread-local base. -/
  tls : y.fsBase = u.fsBase
  /-- The low half of XMM15 is unchanged. -/
  lo : y.regs 46 = u.regs 46
  /-- The high half of XMM15 is unchanged. -/
  hi : y.regs 47 = u.regs 47
  /-- The epilogue preserves the conversion's heap and stack. -/
  memory : y.mem = back.mem
  /-- This is the concrete script error, distinct from a parser error. -/
  tag : y.regs 0 = btcdAMD64ErrorITabBase
  /-- The object is the conversion's actual return value. -/
  object : y.regs 3 = window 5

/-- The error return reloads the original checker state and reaches the
parser through the encoding frame's saved link. -/
theorem DerReply.rejectWithFrame (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) (entry : EncodingReturnFrame m t u method) :
    ∃ y, DerReturned fault scratch u z c back y := by
  have fn := (entry.code (base := btcdAMD64CheckSignatureEncodingBase)
    (bytes := btcdAMD64CheckSignatureEncoding) 2 rfl).after
      (run.kept.trans (reply.box.kept.trans reply.kept))
  have pc : back.pc = btcdAMD64CheckSignatureEncodingBase + derLink fault := by
    rw [reply.result]
    exact reply.box.link
  have sp : back.regs 4 = valueFrame := by
    rw [reply.result]
    change c.regs 4 + 8 = _
    rw [reply.box.stack]
    rfl
  have done := derReject (r := back.regs) (f := back.flags) (fs := back.fsBase) fault fn.1 fn.2.1
    (readable (by decide)) sp (reply.base run) (reply.linkToParserWithFrame run entry) (by decide)
  rw [← pc] at done
  obtain ⟨pre, y, trace, ret, step, addr, top, bp, thread, fs, lo, hi, mem, tag, obj⟩ := done
  rw [reply.result] at thread obj fs lo hi
  obtain ⟨_, _, base, l, h⟩ := reply.box.thread
  exact ⟨y, run, reply, ⟨pre, y, trace, ret, step, rfl⟩, addr, top, bp,
    thread.trans reply.guard.1, fs.trans (base.trans run.thread.2.1),
    lo.trans (l.trans run.thread.2.2.1), hi.trans (h.trans run.thread.2.2.2), mem, tag, obj⟩

/-- The epilogue selected by the conversion link returns the concrete
error through the parser's saved call site. -/
theorem DerReply.reject (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) (entry : EncodingRequest m flags i signature key t u method) :
    ∃ y, DerReturned fault scratch u z c back y := by
  exact reply.rejectWithFrame run entry.returnFrame

/-- The conversion's three error fields are available at parser re-entry. -/
theorem DerReturned.fields (result : DerReturned fault scratch u z c back y) :
    ErrorAt y.mem (window 5) (word fault.code) fault.message.2.1 fault.message.2.2 := by
  rw [result.memory]
  exact result.reply.fields

/-- All protected caller bytes remain unchanged up to parser re-entry. -/
theorem DerReturned.kept (result : DerReturned fault scratch u z c back y) :
    Core.Heap.Preserved live old 296 u.mem y.mem := by
  rw [result.memory]
  exact result.run.kept.trans (result.reply.box.kept.trans result.reply.kept)

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
