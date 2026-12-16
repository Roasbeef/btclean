import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamVersion

/-!
  # The writer returns the version count

  Checked claims:
  * The SHA service appends the four bytes to the initial
    stream and resumes the same caller with a nil error.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}


/-- The returned writer state contains the version prefix and
the original slice, table and live caller. -/
structure VersionWritten (method : UInt8) (v : UInt32) (q t : State) : Prop where
  /-- The actual pushed link resumes the caller at its error test. -/
  pc : t.pc = btcdAMD64TxEncodeBodyBase + 139
  /-- The prologue's BP, SP, thread and vector values are back. -/
  caller : t.regs 4 = bodySP ∧ t.regs 5 = bodySP + 112 ∧ t.regs 14 = 0x6000 ∧
    t.fsBase = q.fsBase ∧ t.regs 46 = 0 ∧ t.regs 47 = 0
  /-- The reply reports the requested count and no error. -/
  result : t.regs 0 = 4 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0
  /-- The eight body arguments are recoverable from the measured slots. -/
  saved : BodySlots t.mem
  /-- Both outer links and the signing method survive. -/
  slots : SerializerSlots method t.mem
  /-- The caller still has its active release for the same channel. -/
  active : ActiveDefer t.mem
  /-- The transaction and field encoders remain installed. -/
  linked : SigningSerial t.mem
  /-- The SHA methods and descriptors remain installed. -/
  methods : DriverImages t.mem
  /-- The goroutine guard is intact. -/
  guard : readLE t.mem (0x6000 + 16) 8 = 0x7000
  /-- The dynamic interface still dispatches to the same writer. -/
  table : readLE t.mem (writerPtr + 24) 8 = btcdAMD64ShaWriteBase
  /-- The slice still contains the four transmitted bytes. -/
  source : ShaReply.argument t.mem buffer 4 = Codec.encode v
  /-- The digest now represents the version as the first stream prefix. -/
  stream : ShaStream.At t.mem hashPtr (Codec.encode v)
  /-- The body prologue and the first service use the same bounded regions. -/
  frame : HashFrame q.mem t.mem 392

/-- For every private stack the first request admits a concrete
response with the four-byte stream, unchanged slice and saved arguments. -/
theorem VersionAt.written {v : UInt32} (state : VersionAt method v q d) (scratch : Memory) :
    ∃ t, ShaWriteGrant scratch (btcdAMD64TxEncodeBodyBase + 139) [] (Codec.encode v) d t ∧
      VersionWritten method v q t := by
  obtain ⟨t, reply⟩ := state.request.grant scratch
  have effect := state.effect reply
  have kept := effect.driver.kept (by decide)
  obtain ⟨sp, bp, thread, seg, lo, hi⟩ := state.call.caller
  obtain ⟨top, base, gor, fs, low, high⟩ := reply.caller
  obtain ⟨ptr, addr, len, _⟩ := state.call.args
  refine ⟨t, reply, reply.pc,
    ⟨by rw [top, sp]; rfl, base.trans bp, gor.trans thread, fs.trans seg, low.trans lo,
      high.trans hi⟩, ⟨reply.result.1.trans len, reply.result.2⟩, effect.saved state.saved,
    effect.slots state.slots, effect.active state.active, SigningSerial.after state.linked kept,
    state.methods.after kept,
    (kept _ _ (RV64.EngineWitness.low (by decide))
      (separate (by decide) (by decide) (by decide))).trans state.guard,
    effect.target.trans state.table, ?_, ?_, ?_⟩
  · rw [← addr, ← len]
    exact reply.source
  · rw [← ptr]
    exact reply.stream
  intro a n stack objects
  exact (effect.driver a n stack objects).trans (state.call.frame.driver a n stack objects)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
