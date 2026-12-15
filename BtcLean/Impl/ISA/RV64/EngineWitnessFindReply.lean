import BtcLean.Impl.ISA.RV64.EngineWitnessFindRequest

/-!
  # The byte service for the RV64 deletion output

  Checked claims:
  * The guarded request receives a fresh 25-byte output buffer.
  * The private scratch may vary independently of the earlier
    encoding allocation. Neither can disturb the saved link.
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

variable {f g c e : State} {idx len : Nat}

/-- Only the measured deletion call asks for this buffer. The
runtime may replace every byte below the caller's stack pointer. -/
def findReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdRV64MakeSliceBase ∧ s.regs 1 = btcdRV64FindAndDeleteBase + 84 ∧
      s.regs 2 = findSP ∧ s.regs 27 = 0x6000 ∧
      (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat ∧
      s.regs 10 = btcdRV64ByteTypeBase ∧ readLE s.mem (s.regs 10) 8 = 1 ∧
      s.regs 11 = 0 ∧ s.regs 12 = 25 then
    some (resume s deletionPtr (bufferHeap findSP deletionPtr (s.regs 12) scratch s.mem))
  else none

/-- The returned buffer comes after the pattern and leaves the
entire caller's live data available for the scan. -/
structure FindAllocation (scratch : Memory) (g u : State) : Prop where
  /-- The byte service answers this actual request. -/
  reply : findReply scratch g = some u
  /-- Every protected byte and the caller's registers survive. -/
  caller : Next.Resumes (bufferLive findSP deletionPtr) g u
  /-- The returned slice starts after every possible encoding. -/
  ptr : u.regs 10 = deletionPtr
  /-- The returned storage is separate from protected data. -/
  fresh : Allocated permissions (bufferLive findSP deletionPtr) findSP deletionPtr 25
  /-- The entire newly allocated region contains zeroes. -/
  clear : ∀ i, i < 25 → u.mem (deletionPtr + word i) = 0
  /-- The service may write the entire private stack. -/
  stack : Span permissions.writable 0x7000 (findSP.toNat - 0x7000)

/-- The guarded service can answer every reached request with
any private stack contents. -/
theorem FindRequest.allocate (request : FindRequest f g) (scratch : Memory) :
    ∃ u, FindAllocation scratch g u := by
  have ask := request.call
  have space : Allocated permissions (bufferLive findSP deletionPtr) findSP deletionPtr 25 :=
    bufferSpace (by decide) (by decide) (by decide) (by decide)
  refine ⟨resume g deletionPtr (bufferHeap findSP deletionPtr (g.regs 12) scratch g.mem),
    ?_, ⟨rfl, rfl, rfl, bufferKeeps _ (by rw [ask.size]; exact space)⟩, rfl, space,
    ?_, writable (by decide) (by decide)⟩
  · unfold findReply
    exact ite_eq_left ⟨ask.pc, ask.link, ask.stack, ask.thread,
      by rw [ask.thread, ask.stack, request.guard]; decide,
      ask.ptr, ask.stride, ask.empty, ask.size⟩
  intro i hi
  change bufferHeap findSP deletionPtr (g.regs 12) scratch g.mem _ = 0
  unfold bufferHeap
  apply LegacyBuffer.clear_byte
  rw [ask.size]
  exact hi

/-- The service preserves all non-stack live reads from before the call. -/
theorem FindAllocation.kept (alloc : FindAllocation scratch g u) :
    Core.Heap.Preserved live old 296 g.mem u.mem := by
  intro x n span gap
  exact alloc.caller.2.2.2.read ⟨span.1, fun i hi =>
    ⟨(span.2 i hi).1.trans_le (by decide),
      outside (by decide) (by decide) span gap i hi⟩⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
