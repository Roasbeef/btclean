import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagRequest

/-!
  # The measured RV64 method buffer service

  Checked claims:
  * The allocator accepts only the measured call and a four-byte pointer-free slice.
  * The buffer lies above the private channel element and below the copy arrays.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The signing method buffer lies above the element returned to the channel. -/
def tagPtr : Word := window 6 + 1728

/-- The allocator uses only its lower private stack and the exact
requested length. The no-growth guard and byte descriptor are checked. -/
def tagReply (scratch : Memory) (a : State) : Option State :=
  if a.pc = btcdRV64MakeSliceBase ∧ a.regs 1 = btcdRV64BinaryWriteBase + 98 ∧
      a.regs 2 = tagSP ∧ a.regs 27 = 0x6000 ∧
      (readLE a.mem (a.regs 27 + 16) 8).toNat < (a.regs 2).toNat ∧
      a.regs 10 = btcdRV64ByteTypeBase ∧ readLE a.mem (a.regs 10) 8 = 1 ∧
      readLE a.mem (a.regs 10 + 8) 8 = 0 ∧ a.regs 11 = 4 ∧ a.regs 12 = 4 then
    some (resume a tagPtr (bufferHeap tagSP tagPtr (a.regs 12) scratch a.mem))
  else none

/-- A four-byte fresh allocation changes neither the earlier
serialized body nor the element already handed to the channel. -/
structure TagGrant (scratch : Memory) (a b : State) : Prop where
  /-- The runtime helper receives the actual request. -/
  reply : tagReply scratch a = some b
  /-- The caller resumes at its own link, stack and goroutine. -/
  caller : Next.Resumes (bufferLive tagSP tagPtr) a b
  /-- The lower stack and four new bytes are the entire memory effect. -/
  mem : b.mem = bufferHeap tagSP tagPtr 4 scratch a.mem
  /-- The returned slice begins at the designated fresh address. -/
  ptr : b.regs 10 = tagPtr
  /-- The earlier eight-byte allocation lies below the fresh object. -/
  extent : buffer.toNat + 8 ≤ tagPtr.toNat ∧ tagPtr.toNat + 4 ≤ (window 7).toNat
  /-- The allocation is fresh, aligned, readable and writable. -/
  fresh : Allocated permissions (bufferLive tagSP tagPtr) tagSP tagPtr 4
  /-- Every requested byte starts at zero. -/
  clear : ∀ j, j < 4 → b.mem (tagPtr + word j) = 0
  /-- The private stack is writable up to the saved link. -/
  stack : Span permissions.writable 0x7000 (tagSP.toNat - 0x7000)

/-- Every private stack choice admits the requested four-byte object. -/
theorem TagRequest.grant (call : TagRequest baseMem method prior a) (scratch : Memory) :
    ∃ b, TagGrant scratch a b := by
  have space : Allocated permissions (bufferLive tagSP tagPtr) tagSP tagPtr 4 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  refine ⟨resume a tagPtr (bufferHeap tagSP tagPtr 4 scratch a.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ space⟩, rfl, rfl,
    by decide, space, ?_, writable (by decide) (by decide)⟩
  · unfold tagReply
    rw [call.count.2]
    exact ite_eq_left ⟨call.pc, call.link, call.caller.1, call.caller.2,
      by rw [call.caller.1, call.caller.2, call.ready.guard]; decide,
      call.ptr, call.descriptor.1, call.descriptor.2, call.count.1, rfl⟩
  intro j hj
  change bufferHeap tagSP tagPtr 4 scratch a.mem _ = 0
  exact LegacyBuffer.clear_byte j hj

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
