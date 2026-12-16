import BtcLean.Impl.ISA.Core.ShaExtend
import BtcLean.Impl.ISA.X86.VerifyUnlockShaWritten
import BtcLean.Impl.ISA.X86.VerifyUnlockWriterEntry

/-!
  # Extending the x86-64 legacy SHA-256 stream

  The explicit Write response decodes the current receiver and
  the actual RSI and RDX range. All scratch bytes below the live
  return link may change. The ABI return value is the receiver.

  Checked claims:
  * The initialized case agrees exactly with the earlier Write contract.
  * An admitted response exists for every scratch memory.
  * The receiver extends the previous message by just the selected bytes.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

variable {slot link : Word} {scratch : Memory} {bytes inputBytes : List UInt8}

/-- The incremental Write service reads the current state and the
addressed bytes before replacing its entire private scratch area. -/
def writerReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = coreAMD64Sha256WriteBase then
    some (hashReturn s (s.regs 7) (Core.Sha.extend s.mem (s.regs 7) (s.regs 6) (s.regs 2)) scratch)
  else none

/-- The same entry, receiver, bytes and scratch give precisely the
original first-write response on an initialized receiver. -/
theorem writerReply_initial (init : Core.Sha.Initial call.mem (call.regs 7)) :
    writerReply scratch call = writeReply scratch call := by
  rw [writerReply, writeReply, init.extend_eq]

/-- The admitted return, including the current context and all state
needed by the serializer to continue in the same frame. -/
structure WriterReceipt (bytes inputBytes : List UInt8) (slot link : Word)
    (scratch : Memory) (call out : State) : Prop where
  /-- The pinned call has readable operands and disjoint scratch. -/
  entry : WriterEntry call slot link
  /-- The state at entry represents exactly the previous prefix. -/
  prior : Core.Sha.Buffered call.mem writerContext bytes
  /-- The actual source slice supplies every new byte. -/
  argument : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = inputBytes
  /-- This return follows the explicit incremental Write model. -/
  reply : writerReply scratch call = some out
  /-- The serializer resumes at the actual saved return address. -/
  pc : out.pc = link
  /-- The nested link was popped and RAX names the receiver. -/
  result : out.regs 4 = slot + 8 ∧ out.regs 0 = writerContext
  /-- All callee-saved registers remain available to the serializer. -/
  kept : out.regs 3 = call.regs 3 ∧ out.regs 5 = call.regs 5 ∧ out.regs 12 = call.regs 12 ∧
    out.regs 13 = call.regs 13 ∧ out.regs 14 = call.regs 14 ∧ out.regs 15 = call.regs 15
  /-- The caller resumes on its original thread with DF clear. -/
  thread : out.fsBase = 0x6000 ∧ out.directionFlag = false
  /-- The chaining words, count and pending bytes encode the extended input. -/
  data : Core.Sha.Buffered out.mem writerContext (bytes ++ inputBytes)
  /-- Reads disjoint from the receiver and the full scratch area survive. -/
  frame : ∀ a n, DisjointRead (scratchAt slot) 4096 a n →
    DisjointRead writerContext 104 a n → readLE out.mem a n = readLE call.mem a n

/-- Each permitted scratch memory gives an actual modeled response
with exactly the combined stream in the updated receiver. -/
theorem WriterEntry.extend (h : WriterEntry call slot link)
    (prior : Core.Sha.Buffered call.mem writerContext bytes)
    (actual : ShaReply.argument call.mem (call.regs 6) (call.regs 2) = inputBytes)
    (fits : bytes.length + inputBytes.length < 2 ^ 64) (scratch : Memory) :
    ∃ out, WriterReceipt bytes inputBytes slot link scratch call out := by
  let m := Core.Sha.extend call.mem (call.regs 7) (call.regs 6) (call.regs 2)
  have ctx := h.receiver.1
  have buf : Core.Sha.Buffered m writerContext (bytes ++ inputBytes) := by
    unfold m
    rw [ctx]
    exact prior.extend fits actual
  have kept : Scan.Framed call.mem m writerContext 104 := by
    unfold m
    rw [ctx]
    exact Core.Sha.extendFramed _ _ _ _
  have frame := scratchFrame m scratch (call.regs 4)
  have gap := h.receiver.2.2.2
  rw [ctx] at gap
  have next := buf.after frame (by simpa using gap.storeField 0 4096 (by decide))
  refine ⟨hashReturn call (call.regs 7) m scratch, h, prior, actual,
    by rw [writerReply, ite_eq_left h.text.1], h.back.1, ⟨?_, ctx⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨h.thread.1, (VerifyWitness.resume_direction call (call.regs 7)).1⟩, next, ?_⟩
  · change call.regs 4 + 8 = slot + 8
    rw [h.top.1]
  intro a n low obj
  exact (frame a n (by rw [h.top.1]; exact low)).trans (kept a n obj)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
