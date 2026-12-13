import BtcLean.Impl.ISA.RV64.EvalPayloadBuffer
import BtcLean.Impl.ISA.SpendImages

/-!
  # The RV64 interpreter's stack helper call with a live source

  The reader allocation remains protected while the stack helper
  allocates and fills its own element. The resolved jump slot lives
  outside the interpreter's output fields and both frames.

  Checked claims:
  * The original bulk-copy binding survives through the first push.
  * After the two heap calls and any library copy the linked helper
    returns with an independent copy of the token bytes.
  * Live executable images survive the helper and its return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp buf fresh ptr guard canary a : Word} {n : Nat}
  {m out heap : Memory} {r regs : Nat → Word} {s t : State} {bytes : List UInt8}

/-- The loaded PLT entry and its jump slot must remain protected when
the length selects the bulk copy. The library only receives the live
set for the actual source and the newly allocated header. -/
def Library (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (r : Nat → Word) (m : Memory) (n : Nat) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size ∧
    Span live (bias + coreRV64MemmoveSlot) 8 ∧
    DisjointRead (sp + -112) 112 (bias + coreRV64MemmoveSlot) 8 ∧
    Numeric.SeparateData r sp (bias + coreRV64MemmoveSlot) 8 ∧
    ∀ buf, Heap.Fresh live p.readable p.writable 0 0 buf n →
      ∀ header, StackMove.Allocation (withBuffer live buf n) p header →
        Memmove.Runtime p (StackCopy.withHeader (withBuffer live buf n) header) fn response

/-- The reader's checked instructions and allocation preserve the PLT
bytes and slot value needed at the entry to the insertion helper. -/
theorem Library.after (lib : Library p live response bias fn sp r m n)
    (run : Allocated p live response base sp buf n ⟨base, r, m⟩ t)
    (write : Span p.writable (sp + -112) 112)
    (frame : AfterRead r m heap sp) (keep : Kept live sp heap t.mem)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf n) :
    StackCopy.Bulk p (withBuffer live buf n) response bias fn (sp + -112) n t.mem := by
  intro many
  obtain ⟨⟨mapped, exec, access, value, bit⟩, code, slot, low, safe, runtime⟩ := lib many
  have same := (keep.external slot low safe.1).trans ((frame _ _ low safe.1).trans
    (pending_read m safe.2))
  unfold Allocated at run
  exact ⟨⟨run.mapped mapped exec code, exec, access, same.trans value, bit⟩,
    code.mono (fun _ h => .inl h), writableApart write exec.2,
    slot.mono (fun _ h => .inl h), low, runtime buf reader⟩

/-- The linked helper executes its heap and copy calls, then reaches
the actual return instruction and takes that step. -/
def Insertion (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf fresh ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ u before, StackCopy.Calls p (withBuffer live buf n) response (base + -0x4b752)
      fn (sp + -112) buf fresh ptr n s u ∧ CheckedTrace p u before ∧
    (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧ CheckedStep p before t

/-- The two allocations, copy and return preserve the live executable images. -/
theorem Insertion.mapped {code : Array (BitVec 8)}
    (run : Insertion p live response base fn sp buf fresh ptr n s t)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨u, before, calls, path, _, step⟩ := run
  exact CheckedTrace.mapped (path.tail step)
    (calls.mapped image ex (span.mono fun _ h => .inl h)) ex.2

/-- The linked stack copy returns after protecting the original reader
buffer across two allocations and any required memmove. -/
theorem insert
    (env : StackCopy.Inputs p live m regs (bias + coreRV64EvalScriptBase + -0x4b752)
      (sp + -112) guard canary)
    (empty : Output.Header m (regs 10) 0 0 0)
    (payload : Output.Holds m (regs 12) buf (buf + word bytes.length) bytes)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : StackCopy.Runtime p (withBuffer live buf bytes.length) response
      (bias + coreRV64EvalScriptBase + -0x4b752) (sp + -112)
      ⟨bias + coreRV64EvalScriptBase + -0x4b752, regs, m⟩)
    (data : StackCopy.DataRuntime p (withBuffer live buf bytes.length) response
      (bias + coreRV64EvalScriptBase + -0x4b752) (sp + -112) bytes.length
      ⟨bias + coreRV64EvalScriptBase + -0x4b752, regs, m⟩)
    (lib : StackCopy.Bulk p (withBuffer live buf bytes.length) response bias fn
      (sp + -112) bytes.length m) :
    ∃ fresh ptr t, Insertion p live response (bias + coreRV64EvalScriptBase) fn sp
        buf fresh ptr bytes.length ⟨bias + coreRV64EvalScriptBase + -0x4b752, regs, m⟩ t ∧
      StackMove.Allocation (withBuffer live buf bytes.length) p fresh ∧
      Heap.Fresh (StackCopy.withHeader (withBuffer live buf bytes.length) fresh)
        p.readable p.writable 0 0 ptr bytes.length ∧
      StackCopy.Filled (withBuffer live buf bytes.length) regs (sp + -112)
        fresh ptr m bytes t := by
  have gap := (reader.apart env.frame).flip
  have more : StackCopy.Inputs p (withBuffer live buf bytes.length) m regs
      (bias + coreRV64EvalScriptBase + -0x4b752) (sp + -112) guard canary :=
    env.mono fun _ h => .inl h
  rw [(copyTarget bias).1] at more header data
  obtain ⟨fresh, ptr, u, calls, alloc, storage, before, t, path, ret, step, filled⟩ :=
    StackCopy.returns_payload more empty payload (bufferLive reader) reader.1.2.1
      gap pos bound header data lib
  refine ⟨fresh, ptr, t, ⟨u, before, ?_, path, ret, step⟩, alloc, storage, filled⟩
  rw [(copyTarget bias).1]
  exact calls

end BtcLean.Impl.ISA.RV64.Eval.Payload
