import BtcLean.Impl.ISA.RV64.EngineWitnessDerReply
import BtcLean.Impl.ISA.RV64.ExecuteDerReject

/-!
  # The RV64 return from a failed DER check

  The call retained its parser return link while preparing and boxing
  the selected error. Each site's epilogue passes the actual interface
  pair back through that link.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * The runtime may use every private stack byte without disturbing
    the parser link or the boxed object.
  * Every checked epilogue returns the error to the same parser.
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
open DerFailure

variable {fault : DerFailure} {c back y : State} {scratch : Memory}

/-- The conversion leaves the encoding frame's original parser link intact. -/
theorem DerReply.linkToParserWithFrame (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault)
    (entry : SignatureEncodingFrame m flags i signature t u method) :
    readLE back.mem policySP 8 = btcdRV64ParseBaseSigAndPubkeyBase + 222 := by
  rw [reply.read _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)),
    reply.box.stores, localError, (separate (by decide) (by decide) (by decide)).read_store,
    (separate (by decide) (by decide) (by decide)).read_store,
    (separate (by decide) (by decide) (by decide)).read_store, run.spills, policySpills,
    (separate (by decide) (by decide) (by decide)).read_store,
    show policySP + 0 = policySP from add_zero _,
    Scan.read_eight,
    entry.call.link]

/-- The return link after the service is the original parser call's link. -/
theorem DerReply.linkToParser (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) (entry : EncodingRequest m flags i signature key t u method) :
    readLE back.mem policySP 8 = btcdRV64ParseBaseSigAndPubkeyBase + 222 :=
  reply.linkToParserWithFrame run entry.signatureFrame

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
  pc : y.pc = btcdRV64ParseBaseSigAndPubkeyBase + 222
  /-- The parser's stack pointer is restored. -/
  stack : y.regs 2 = encodingSP
  /-- The selected goroutine remains live. -/
  thread : y.regs 27 = 0x6000
  /-- The epilogue preserves the conversion's heap and stack. -/
  memory : y.mem = back.mem
  /-- This is the concrete script error, distinct from a parser error. -/
  tag : y.regs 10 = btcdRV64ErrorITabBase
  /-- The object is the conversion's actual return value. -/
  object : y.regs 11 = window 5

/-- The selected epilogue returns the boxed error to the saved
parser call site for either public key length. -/
theorem DerReply.rejectWithFrame (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault)
    (entry : SignatureEncodingFrame m flags i signature t u method) :
    ∃ y, DerReturned fault scratch u z c back y := by
  have fn := (entry.code (base := btcdRV64CheckSignatureEncodingBase)
    (bytes := btcdRV64CheckSignatureEncoding) 3 rfl).after
      (run.kept.trans (reply.box.kept.trans reply.kept))
  have pc : back.pc = btcdRV64CheckSignatureEncodingBase + derLink fault := by
    rw [reply.result]
    exact reply.box.link
  have sp : back.regs 2 = policySP := by
    rw [reply.result]
    exact reply.box.stack
  have done := derReject (r := back.regs) fault fn.1 fn.2.1
    sp (reply.linkToParserWithFrame run entry) (by decide) ⟨by decide, readable (by decide)⟩
  rw [← pc] at done
  obtain ⟨pre, y, trace, ret, step, addr, top, thread, mem, tag, obj⟩ := done
  rw [reply.result] at thread obj
  exact ⟨y, run, reply, ⟨pre, y, trace, ret, step, rfl⟩, addr, top,
    thread.trans reply.guard.1, mem, tag, obj⟩

/-- The epilogue selected by the conversion link returns the concrete
error through the parser's saved call site. -/
theorem DerReply.reject (reply : DerReply fault scratch z c back)
    (run : DerErrorEntry u z fault) (entry : EncodingRequest m flags i signature key t u method) :
    ∃ y, DerReturned fault scratch u z c back y :=
  reply.rejectWithFrame run entry.signatureFrame

/-- The conversion's three error fields are available at parser re-entry. -/
theorem DerReturned.fields (result : DerReturned fault scratch u z c back y) :
    ErrorAt y.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2 := by
  rw [result.memory]
  exact result.reply.fields

/-- All protected caller bytes remain unchanged up to parser re-entry. -/
theorem DerReturned.kept (result : DerReturned fault scratch u z c back y) :
    Core.Heap.Preserved live old 296 u.mem y.mem := by
  rw [result.memory]
  exact result.run.kept.trans (result.reply.box.kept.trans result.reply.kept)

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
