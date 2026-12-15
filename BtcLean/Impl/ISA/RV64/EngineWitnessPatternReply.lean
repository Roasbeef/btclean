import BtcLean.Impl.ISA.Spend.SignatureCapacity
import BtcLean.Impl.ISA.RV64.EngineWitnessBufferSpace

/-!
  # A bounded runtime response for the original signature pattern

  The runtime service is a model. Its reply depends on the actual
  linked entry, return site, byte descriptor, length and capacity.
  It can use any bytes on the available stack below the caller.

  Checked claims:
  * Each reached request obtains a fresh writable buffer of its actual
    size with every byte zero, preserving caller data and the script.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- The allocator responds only at the three guarded push sites
and returns a fresh zeroed byte range of the requested capacity. -/
def patternReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdRV64MakeSliceBase ∧
      (s.regs 1 = btcdRV64PushEncodingBase + 244 ∨
       s.regs 1 = btcdRV64PushEncodingBase + 202 ∨
       s.regs 1 = btcdRV64PushEncodingBase + 86) ∧
      s.regs 2 = patternSP ∧ s.regs 27 = 0x6000 ∧
      (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat ∧
      s.regs 10 = btcdRV64ByteTypeBase ∧ readLE s.mem (s.regs 10) 8 = 1 ∧
      s.regs 11 = 0 ∧ 0 < (s.regs 12).toNat ∧ (s.regs 12).toNat ≤ 523 then
    some (resume s patternPtr (bufferHeap patternSP patternPtr (s.regs 12) scratch s.mem))
  else none

/-- The fresh pattern buffer follows the other calls' live objects
and the arbitrary stack does not overwrite the caller. -/
structure PatternAllocation (scratch : Memory) (bytes : List UInt8) (s t : State) : Prop where
  /-- The concrete byte allocator processed this actual request. -/
  reply : patternReply scratch s = some t
  /-- The service restores the link and all live storage. -/
  caller : Next.Resumes (bufferLive patternSP patternPtr) s t
  /-- The pointer designates the separate pattern region. -/
  ptr : t.regs 10 = patternPtr
  /-- All requested bytes are aligned as a block and writable. -/
  fresh : Allocated permissions (bufferLive patternSP patternPtr) patternSP patternPtr
    (Script.pushEncoding bytes).length
  /-- The allocated bytes are initially zero. -/
  clear : ∀ i, i < (Script.pushEncoding bytes).length → t.mem (patternPtr + word i) = 0
  /-- Every possible scratch byte is writable. -/
  stack : Span permissions.writable 0x7000 (patternSP.toNat - 0x7000)

/-- Each measured encoding branch reaches a serviceable request,
independently of all lower stack contents chosen by the runtime. -/
theorem PatternRequest.allocate (request : PatternRequest bytes k l)
    (limit : bytes.length ≤ 520) (scratch : Memory) :
    ∃ t, PatternAllocation scratch bytes l t := by
  have ask := request.call
  have small := signatureTotal limit
  have cap : (l.regs 12).toNat = (Script.pushEncoding bytes).length := by
    rw [ask.size, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have space : Allocated permissions (bufferLive patternSP patternPtr) patternSP patternPtr
      (Script.pushEncoding bytes).length :=
    bufferSpace (by decide) (by decide)
      (le_trans (Nat.add_le_add_left small _) (by decide)) (by decide)
  refine ⟨resume l patternPtr (bufferHeap patternSP patternPtr (l.regs 12) scratch l.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ (cap.symm ▸ space)⟩, rfl, space,
    by
      intro i hi
      change bufferHeap patternSP patternPtr (l.regs 12) scratch l.mem _ = 0
      unfold bufferHeap
      apply LegacyBuffer.clear_byte
      exact hi.trans_eq cap.symm,
    writable (by decide) (by decide)⟩
  unfold patternReply
  refine ite_eq_left ⟨ask.pc, ?_, ask.stack, ask.thread,
    by rw [ask.thread, ask.stack, request.guard]; decide,
    ask.ptr, ask.stride, ask.empty, ?_, cap.trans_le small⟩
  · rw [ask.link, patternLink]
    split_ifs <;> simp
  · rw [cap, signaturePush_length limit]
    split_ifs <;> omega

/-- Every pre-existing immutable byte survives the runtime call. -/
theorem PatternAllocation.kept (alloc : PatternAllocation scratch bytes s t) :
    Core.Heap.Preserved live old 296 s.mem t.mem := by
  intro x n span gap
  exact alloc.caller.2.2.2.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
