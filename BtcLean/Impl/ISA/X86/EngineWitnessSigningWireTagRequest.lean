import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagMeasure

/-!
  # The measured x86-64 four-byte allocator call

  Checked claims:
  * The four-byte size and empty slice supply the actual allocation argument registers.
  * The new link and local length save preserve both caller frames.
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

variable {sp : Word} {origin : Memory}

/-- The request carries the measured tag size, allocator arguments,
saved interfaces and actual caller. -/
structure TagRequest (origin : Memory) (method : UInt8)
    (prior : List UInt8) (k : State) : Prop where
  /-- The previous stream, byte type and all relevant code remain live. -/
  data : ReleaseData origin k.mem prior
  /-- The caller's saved links and prior hash pointer remain live. -/
  upper : CallbackSlots k.mem
  /-- The earlier check of the interface arguments is still valid. -/
  slots : TagSlots method k.mem
  /-- The checked allocation request targets the linked slice routine. -/
  pc : k.pc = btcdAMD64MakeSliceBase
  /-- Its pushed link returns to the binary writer after the call. -/
  link : readLE k.mem (k.regs 4) 8 = btcdAMD64BinaryWriteBase + 124
  /-- The length saved before the call is the measured four bytes. -/
  saved : readLE k.mem (tagSP + 80) 8 = 4
  /-- The callee receives the current frame, base and goroutine. -/
  caller : k.regs 4 = tagSP - 8 ∧ k.regs 5 = tagSP + 200 ∧
    k.regs 14 = 0x6000 ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The type is one byte and both integer arguments are four. -/
  args : k.regs 0 = btcdAMD64ByteTypeBase ∧ k.regs 3 = 4 ∧ k.regs 1 = 4

/-- The returned length and nil slice lead to a checked request for
four bytes. The pushed link is separate from all saved caller words. -/
theorem TagMeasured.request (state : TagMeasured origin method prior v)
    (space : TxCopy.Buffers permissions body) :
    ∃ k, CheckedTrace (hashAccess space.outputs.grant) v k ∧
      TagRequest origin method prior k ∧ k.fsBase = v.fsBase := by
  have prev := wirePrior space
  have img := wireLoaded space state.data.pool.binaryWrite
  obtain ⟨sp, bp, gor, low, high⟩ := state.caller
  obtain ⟨_, k, steps, pc, stack, base, g, fs, l, h, typ, len, cap, mem⟩ :=
    wireTagAllocate (p := hashAccess space.outputs.grant) (r := v.regs)
      (f := v.flags) (fs := v.fsBase) img.1 img.2.1
      (wireWritable prev (by decide) (by decide)) (wireWritable prev (by decide) (by decide))
      sp state.result.1 state.result.2.1
  rw [← state.pc] at steps
  have frame : Framed v.mem k.mem (tagSP - 8) 96 := by
    rw [mem]
    intro a n away
    have slot := away.storeField 88 8 (by decide)
    erw [(away.storeField 0 8 (by decide)).read_store, slot.read_store]
  refine ⟨k, steps, ⟨state.data.stack frame (by decide) (by decide),
    state.upper.keep frame (by decide), state.slots.keep frame (by decide), pc, ?_, ?_,
    ⟨stack, base.trans bp, g.trans gor, l.trans low, h.trans high⟩, typ, len, cap⟩, fs⟩
  · rw [mem, stack]
    exact Scan.read_eight _ _ _
  rw [mem, (show DisjointRead (tagSP - 8) 8 (tagSP + 80) 8 from
    separate (by decide) (by decide) (by decide)).read_store, readLE_store64]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
