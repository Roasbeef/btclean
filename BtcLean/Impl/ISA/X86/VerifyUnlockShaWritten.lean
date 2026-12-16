import BtcLean.Impl.ISA.X86.VerifyUnlockShaEffects

/-!
  # Core SHA-256 Write on the x86-64 input

  The checked caller supplies the actual receiver and selected
  readable input to the modeled service. Only the receiver and
  4 KiB of scratch below the saved address may change.

  Checked claims:
  * The service resumes at the saved link after updating the receiver.
  * The receiver stores the partial SHA-256 computation of the key.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

/-- At the linked Write entry the model returns the receiver in RAX
and takes all message bytes from the actual RSI and RDX arguments. -/
def writeReply (scratch : Memory) (s : State) : Option State :=
  if s.pc = coreAMD64Sha256WriteBase then
    some (hashReturn s (s.regs 7) (Core.Sha.write s.mem (s.regs 7) (s.regs 6) (s.regs 2)) scratch)
  else none

/-- A Write service has returned from the reached call. The caller
now has the complete blocks' state and the remaining message bytes. -/
structure AfterWrite (key : List UInt8) (scratch : Memory) (call out : State) : Prop where
  /-- The incoming stack permits the modeled response. -/
  entry : LibraryEntry call (coreAMD64EvalScriptBase + 9574)
  /-- The receiver holds the eight specification words and zero count. -/
  init : Core.Sha.Initial call.mem (call.regs 7)
  /-- Scratch and the return slot are separate from the input. -/
  away : DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 6) key.length
  /-- Scratch and the return slot are separate from the receiver. -/
  receiver : DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 7) 104
  /-- The response consumes the actual Write entry state. -/
  reply : writeReply scratch call = some out
  /-- The handler resumes at its length check. -/
  pc : out.pc = coreAMD64EvalScriptBase + 9574
  /-- The RSP register is restored. -/
  top : out.regs 4 = sp
  /-- The frame pointer is restored. -/
  bp : out.regs 5 = sp + 1840
  /-- The receiver in RBX survives the service. -/
  saved : out.regs 3 = sp + 1488#64
  /-- The thread register, script pointer and direction flag are retained. -/
  regs : out.fsBase = 0x6000 ∧ out.regs 12 = call.regs 12 ∧ out.directionFlag = false
  /-- The active chaining state and uncompressed bytes occupy the receiver. -/
  data : Core.Sha.Buffered out.mem (sp + 1488#64) key
  /-- Every read outside the receiver and scratch is preserved. -/
  frame : ∀ a n, DisjointRead (scratchAt (sp - 8)) 4096 a n →
    DisjointRead (sp + 1488#64) 104 a n → readLE out.mem a n = readLE call.mem a n

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual x86-64 call satisfies the modeled Write contract for
any contents of the private scratch region. -/
theorem Writing.returned
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (scratch : Memory) : ∃ out, AfterWrite key scratch call out := by
  have entry := libraryEntry h.call.top h.call.clear h.call.link (by decide)
  let m := Core.Sha.write call.mem (call.regs 7) (call.regs 6) (call.regs 2)
  have prev := entry.resumed (value := call.regs 7) m scratch
  obtain ⟨pc, top, tls, df, obj, bp, script, _, _, _, frame⟩ := prev
  have buf := Core.Sha.written h.initial h.call.length (by have := h.input.bounds.2; omega)
    h.input.bytes
  have kept : Framed call.mem m (call.regs 7) 104 := Core.Sha.writeFramed _ _ _ _
  rw [h.call.receiver] at buf kept
  have data : Core.Sha.Buffered m (sp + 1488#64) key := by
    unfold m
    rw [h.call.receiver]
    exact buf
  refine ⟨hashReturn call (call.regs 7) m scratch, entry, h.initial, ?_, ?_,
    by rw [writeReply, ite_eq_left h.call.pc], pc, top, bp.trans h.call.bp,
    obj.trans h.call.saved, ⟨tls.trans h.call.tls, script, df⟩,
    data.after frame (separate (by decide) (by decide) (by decide)), ?_⟩
  · rw [h.call.top, h.call.src]
    exact (h.stack.storage.2.1.tail.tail.head.2.apart
      (Core.StackItems.prior _ (held (by decide)))).flip
  · rw [h.call.top, h.call.receiver]
    exact separate (by decide) (by decide) (by decide)
  exact fun a n low ctx => (frame a n low).trans (kept a n ctx)

omit supplied in
/-- The Write response respects the full handler frame. -/
theorem AfterWrite.effects (h : AfterWrite key scratch call out) : ShaEffects call.mem out.mem := by
  intro a n low ctx _
  exact h.frame a n (by simpa using low.storeField 0 4096 (by decide)) ctx

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
