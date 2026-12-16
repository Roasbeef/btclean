import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagSize

/-!
  # The RV64 method allocation request

  Checked claims:
  * The linked size result supplies both bounds at the allocation call.
  * The byte type has stride one and no pointer prefix in that same memory.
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

/-- The measured size leads to a four-element allocation using the
actual byte type and original stack guard. -/
structure TagRequest (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (a : State) : Prop where
  /-- The digest and writer remain live. -/
  ready : WireWriter a.mem prior
  /-- The caller supplies the installed allocator and type. -/
  support : WriterSupport baseMem a.mem
  /-- The binary writer's slots survive the count store. -/
  slots : TagSlots method a.mem
  /-- The allocation count is available for the next interface call. -/
  saved : readLE a.mem (tagSP + 88) 8 = 4
  /-- The reached PC is the runtime allocator. -/
  pc : a.pc = btcdRV64MakeSliceBase
  /-- This is a linked call from BinaryWrite. -/
  link : a.regs 1 = btcdRV64BinaryWriteBase + 98
  /-- The active writer frame and thread enter the allocator. -/
  caller : a.regs 2 = tagSP ∧ a.regs 27 = 0x6000
  /-- The allocation is for bytes. -/
  ptr : a.regs 10 = btcdRV64ByteTypeBase
  /-- Both the initial and maximum element counts are four. -/
  count : a.regs 11 = 4 ∧ a.regs 12 = 4

/-- The actual type pointer names a pointer-free one-byte element. -/
theorem TagRequest.descriptor (req : TagRequest baseMem method prior a) :
    readLE a.mem (a.regs 10) 8 = 1 ∧ readLE a.mem (a.regs 10 + 8) 8 = 0 := by
  rw [req.ptr]
  have elem := req.support.byte.1
  exact ⟨(Text.readText (by decide +kernel) elem 0 8 (by decide +kernel)).trans
    (by decide +kernel), (Text.readText (by decide +kernel) elem 8 8 (by decide +kernel)).trans
    (by decide +kernel)⟩

/-- BinaryWrite receives the actual four-byte result, saves the size
and requests the same length and capacity from makeslice. -/
theorem TagMeasured.request (size : TagMeasured baseMem method prior u) :
    ∃ a, CheckedTrace permissions u a ∧ TagRequest baseMem method prior a := by
  have code := size.ready.pool.binaryWrite
  obtain ⟨a, steps, pc, link, sp, gor, typ, len, cap, mem⟩ :=
    wireTagAllocate code.1 code.2.1 (separate (by decide) (by decide +kernel) (by decide))
      (writable (by decide) (by decide)) (by decide) size.caller.1
      size.reply.1 size.reply.2.1
  rw [← size.pc] at steps
  have frame : Framed u.mem a.mem (tagSP + 88) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  exact ⟨a, steps, size.ready.caller frame (by decide) (by decide),
    size.support.stack frame (by decide) (by decide), size.slots.keep frame (by decide) (by decide),
    by rw [mem, readLE_store64], pc, link, ⟨sp, gor.trans size.caller.2⟩, typ, len, cap⟩

/-- The same size query, checked return and allocation request
refer to the descriptor's measured size in the original writer. -/
theorem TagEntry.request (entry : TagEntry baseMem method prior s) :
    ∃ a, CheckedTrace permissions s a ∧ TagRequest baseMem method prior a ∧
      a.regs 11 = readLE s.mem (s.regs 14) 8 := by
  obtain ⟨t, enter, query⟩ := entry.query
  obtain ⟨u, ret, size, eq⟩ := query.measure
  obtain ⟨a, steps, req⟩ := size.request
  refine ⟨a, enter.trans (ret.trans steps), req, ?_⟩
  rw [req.count.1, ← size.reply.1, eq, query.arg.1, query.ready.pool.uint32.1,
    entry.value.1, entry.ready.pool.uint32.1]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
