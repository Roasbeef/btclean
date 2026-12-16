import BtcLean.Impl.ISA.RV64.EngineWitnessSigningScratchCall

/-!
  # The RV64 serializer receives eight fresh bytes

  Checked claims:
  * The allocation is limited to the eight-byte request.
  * The allocator may independently replace its entire private stack.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)

/-- The measured byte type has no pointer fields. -/
theorem ScratchCall.noPointers (call : ScratchCall e a) :
    readLE a.mem (a.regs 10 + 8) 8 = 0 := by
  rw [call.ptr]
  exact (Text.readText (by decide +kernel) call.elem.1 8 8 (by decide +kernel)).trans
    (by decide +kernel)

/-- The scoped no-growth allocator checks the actual link, element,
length and capacity before returning the eight-byte scratch buffer. -/
def scratchReply (scratch : Memory) (a : State) : Option State :=
  if a.pc = btcdRV64MakeSliceBase ∧ a.regs 1 = btcdRV64TxEncodeBase + 124 ∧
      a.regs 2 = serializerSP ∧ a.regs 27 = 0x6000 ∧
      (readLE a.mem (a.regs 27 + 16) 8).toNat < (a.regs 2).toNat ∧
      a.regs 10 = btcdRV64ByteTypeBase ∧ readLE a.mem (a.regs 10) 8 = 1 ∧
      readLE a.mem (a.regs 10 + 8) 8 = 0 ∧ a.regs 11 = 8 ∧ a.regs 12 = 8 then
    some (resume a buffer (bufferHeap serializerSP buffer (a.regs 12) scratch a.mem))
  else none

/-- This allocation is above the channel handle and separate from
the transaction copy arrays. Both the requested storage and the
private runtime stack are writable. -/
structure ScratchGrant (scratch : Memory) (a b : State) : Prop where
  /-- The response uses the actual request. -/
  reply : scratchReply scratch a = some b
  /-- The caller resumes with its stack, thread and live data. -/
  caller : Next.Resumes (bufferLive serializerSP buffer) a b
  /-- The new storage and lower stack account for every changed byte. -/
  mem : b.mem = bufferHeap serializerSP buffer 8 scratch a.mem
  /-- The returned pointer identifies this same allocation. -/
  ptr : b.regs 10 = buffer
  /-- The allocation is above the channel handle within window six. -/
  extent : SerializerChannel.channel.toNat < buffer.toNat ∧
    buffer.toNat + 8 ≤ (window 7).toNat
  /-- These eight bytes are fresh, writable, readable and aligned. -/
  fresh : Allocated permissions (bufferLive serializerSP buffer) serializerSP buffer 8
  /-- Every fresh byte is zero. -/
  clear : ∀ j, j < 8 → b.mem (buffer + word j) = 0
  /-- The private stack is writable up to the encoder link. -/
  stack : Span permissions.writable 0x7000 (serializerSP.toNat - 0x7000)

/-- Each reached length-eight call admits the zeroed buffer and a
second independent choice of private stack contents. -/
theorem ScratchCall.grant (call : ScratchCall e a) (scratch : Memory) :
    ∃ b, ScratchGrant scratch a b := by
  have space : Allocated permissions (bufferLive serializerSP buffer) serializerSP buffer 8 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  refine ⟨resume a buffer (bufferHeap serializerSP buffer 8 scratch a.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ space⟩, rfl, rfl,
    SerializerChannel.addresses.2.2, space, ?_, writable (by decide) (by decide)⟩
  · unfold scratchReply
    rw [call.size.2]
    exact ite_eq_left ⟨call.pc, call.link, call.caller.1, call.caller.2,
      by rw [call.caller.1, call.caller.2, call.guard]; decide,
      call.ptr, call.stride, call.noPointers, call.size.1, rfl⟩
  intro j hj
  change bufferHeap serializerSP buffer 8 scratch a.mem _ = 0
  exact LegacyBuffer.clear_byte j hj

/-- The fresh bytes and private stack leave the installed images intact. -/
theorem ScratchGrant.kept (grant : ScratchGrant scratch a b) :
    Core.Heap.Preserved live old 296 a.mem b.mem := by
  intro x n span gap
  exact grant.caller.2.2.2.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
