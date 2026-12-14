import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigSignature

/-!
  # The two selected CHECKSIG inputs after popping on RV64

  Checked claims:
  * The signature header is returned in the argument registers.
  * Both original headers and the bytes they designate survive.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The returned signature, nil error and main-stack update are
the results of the second reached pop. -/
theorem CheckSigPopped.result (done : CheckSigPopped sig signature key a out) :
    out.pc = btcdRV64OpcodeCheckSigBase + 94 ∧ out.regs 2 = checkSigSP ∧
    out.regs 27 = 0x6000 ∧
    out.mem = afterSignature a.mem
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode) (word key.data.length)
      (sliceCapacity signature.byteSize sig.length key.opcode) ∧
    out.regs 10 = sliceBase 0xc000 0 sig.length signature.opcode ∧
    out.regs 11 = word signature.data.length ∧
    out.regs 12 = sliceCapacity 0 sig.length signature.opcode ∧
    out.regs 13 = 0 ∧ out.regs 14 = 0 := by
  obtain ⟨_, _, _, _, before, _, _, _, _, _, pc, sp, g, heap, result⟩ := done
  rw [before] at heap
  exact ⟨pc, sp, g, heap, result⟩

/-- Every read outside both stack frames, the receiver spill and
the eight-byte depth word has its original value. -/
theorem CheckSigPopped.read (done : CheckSigPopped sig signature key a out)
    (away : DisjointRead checkSigPopSP 1240 x n) (depth : DisjointRead (window 0 + 296) 8 x n) :
    readLE out.mem x n = readLE a.mem x n := by
  rw [done.result.2.2.2.1, afterSignature_read a.mem away depth]

/-- The selected transaction, scripts and code remain live. -/
theorem CheckSigPopped.kept (done : CheckSigPopped sig signature key a out) :
    Core.Heap.Preserved live old 296 a.mem out.mem := by
  intro a n held gap
  exact done.read (outside (by decide) (by decide) held gap)
    (((equalWindow 0 (by decide) 440 (by decide)).apart held).storeField 296 8 (by decide))

/-- Decrementing the depth twice leaves the two original headers
intact in their backing array. -/
theorem CheckSigPopped.slots (done : CheckSigPopped sig signature key a out) :
    PriorSlots (window 2) 2 a.mem out.mem := by
  intro j hj off fit
  have within {z : Word} {n : Nat} (safe : DisjointRead z n (window 2) 48) :
      DisjointRead z n (StackPush.slot (window 2) j + off) 8 := by
    simpa [StackPush.slot, word] using
      (safe.field (24 * j) 24 (by omega)).field off.toNat 8 fit
  apply done.read <;> apply within <;> apply separate <;> decide

/-- The original bytes are still readable via both selected slices.
Their headers are outside the stack's now-empty occupied prefix. -/
theorem CheckSigPopped.items (done : CheckSigPopped sig signature key a out)
    (call : CheckSigCall m i sig h signature key z a) :
    PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature out.mem ∧
    PushItem permissions live m old (window 2) 0xc000 1 signature.byteSize sig.length key
      out.mem := by
  obtain ⟨_, entry, _, _, _, first, second, _⟩ := call
  have saved := entry.2.2.kept.trans done.kept
  exact ⟨first.keep done.slots (by decide) saved, second.keep done.slots (by decide) saved⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
