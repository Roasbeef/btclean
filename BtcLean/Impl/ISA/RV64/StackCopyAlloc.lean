import BtcLean.Impl.ISA.RV64.StackCopyPublish
import BtcLean.Impl.ISA.RV64.EvalSerialize

/-!
  # Two allocation requests for a nonempty RV64 stack element

  The first request obtains the vector header. The second protects
  this header and the original source while requesting new storage
  for exactly the payload. Neither response can set the Script result.

  Checked claims:
  * Both requests reach the linked operator new at distinct return
    addresses and return the exact recorded pointers.
  * The original caller saves and every protected read outside the
    helper frame survive both calls and the header initialization.
  * The second response preserves the constructor registers.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {sp guard canary base fresh buf ptr : Word} {n : Nat}
  {s t : State} {r : Nat → Word} {m out : Memory} {bytes : List UInt8}

/-- A second reached request allocates the payload, preserving the
first allocation, the original live bytes and the saved registers. -/
def DataRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (n : Nat) (start : State) : Prop :=
  ∀ fresh first call,
    ViaNew p live response (base + 0x25ae10) (base + 446) sp 24 fresh start first →
    StackMove.Allocation live p fresh → CheckedTrace p first call →
    call.pc = base + 0x25ae10 → Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size → call.regs 2 = sp →
    sp.toNat % 16 = 0 → call.regs 1 = base + 152 → call.regs 10 = word n →
    0 < n → n ≤ 520 →
    ∃ back, response call = some back ∧ GetOp.Resumes (withHeader live fresh) call back ∧
      Heap.Fresh (withHeader live fresh) p.readable p.writable 0 0 (back.regs 10) n

/-- Two checked paths through operator new, first for a 24-byte
element and then for the nonempty data in that element. -/
def Both (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ first, ViaNew p live response (base + 0x25ae10) (base + 446) sp 24 fresh s first ∧
    ViaNew p (withHeader live fresh) response (base + 0x25ae10) (base + 152) sp
      (word n) ptr first t

/-- A live source vector outside the helper frame keeps both its
header and data across all constructor writes and runtime responses. -/
theorem sourceAfter (env : Inputs p live m r base sp guard canary)
    (payload : Output.Holds m (r 12) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (kept : Heap.Preserved live sp 112 m out) :
    Output.Holds out (r 12) buf (buf + word bytes.length) bytes := by
  refine ⟨payload.1.after (fun i hi =>
    kept _ _ (env.source.1.field i 8 hi) (env.source.2.2.2.1.field i 8 hi)), ?_⟩
  intro i hi
  have same := kept _ _ (src.field i 1 (by omega)) (gap.field i 1 (by omega))
  rw [readByte, readByte] at same
  apply Eq.trans _ (payload.2 i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The second allocator preserves the values needed for either copy path. -/
theorem Acquired.after (held : Acquired sp guard fresh n r s.regs)
    (resume : GetOp.Resumes live s t) : Acquired sp guard fresh n r t.regs := by
  simp (disch := decide) only [Acquired, Kept, resume.2.1]
  exact held

/-- The linked helper requests the stack element followed by the exact
payload length. Both allocations are fresh and the saved caller, live
source and protected memory survive. -/
theorem allocate (env : Inputs p live m r base sp guard canary)
    (empty : Output.Header m (r 10) 0 0 0)
    (payload : Output.Holds m (r 12) buf (buf + word bytes.length) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : Runtime p live response base sp ⟨base, r, m⟩)
    (data : DataRuntime p live response base sp bytes.length ⟨base, r, m⟩) :
    ∃ fresh regs heap, Both p live response base sp fresh (regs 10) bytes.length
        ⟨base, r, m⟩ ⟨base + 152, regs, heap⟩ ∧
      StackMove.Allocation live p fresh ∧
      Heap.Fresh (withHeader live fresh) p.readable p.writable 0 0 (regs 10) bytes.length ∧
      Acquired sp guard fresh bytes.length r regs ∧ Saved heap sp canary r ∧
      Heap.Preserved live sp 112 m heap := by
  obtain ⟨s, first, path, target, image, exec, top, link, size, reply, resumed,
    back, restored, kept, held, fresh⟩ := reserve env empty header
  have initial : ViaNew p live response (base + 0x25ae10) (base + 446) sp 24 (first.regs 10)
      ⟨base, r, m⟩ first :=
    ⟨s, first, path, target, image, exec, top, link, size, reply, resumed, rfl, .refl⟩
  have source := sourceAfter env payload src gap kept
  have align : (first.regs 10).toNat % 8 = 0 := by have := fresh.2.2.1; omega
  obtain ⟨call, run, dest, ret, len, across, same⟩ :=
    requestData (env.code.after kept).mapped env.source.2.1 env.source.2.2.1
      fresh.2.1 align source.1.2.1 source.1.1 pos bound held rfl env.exec
  have trace : CheckedTrace p first call := by
    have eq : (⟨base + 446, first.regs, first.mem⟩ : State) = first := by rw [← back]
    rwa [eq] at run
  have mapped : Text.Mapped call.pc coreRV64OperatorNew call.mem := by
    rw [dest]
    exact trace.mapped (env.alloc.after kept).mapped env.entry.2
  have ex : TextAccess p call.pc coreRV64OperatorNew.size := dest.symm ▸ env.entry
  obtain ⟨t, answer, result, alloc⟩ :=
    data _ _ _ initial fresh trace dest mapped ex across.1.1 env.aligned ret len pos bound
  have still (a : Word) (k : Nat) (span : Span live a k) :
      readLE t.mem a k = readLE first.mem a k := by
    rw [result.2.2.read (priorLive _ span), same,
      clearHeader_frame _ _ _ _ (Heap.Fresh.apart fresh span)]
  have saved : Saved t.mem sp canary r := by
    have slot (off : Word) (hi : off.toNat + 8 ≤ 112) :
        readLE t.mem (sp + off) 8 = readLE first.mem (sp + off) 8 :=
      still _ _ (by simpa using env.frame.field off.toNat 8 hi)
    simp (disch := decide) only [Saved, slot]
    exact restored
  have pc := result.1.trans ret
  have regs := across.after result
  refine ⟨first.regs 10, t.regs, t.mem, ⟨first, initial, ?_⟩, fresh, alloc, regs, saved, ?_⟩
  · have eta : (⟨base + 152, t.regs, t.mem⟩ : State) = t := by rw [← pc]
    rw [eta]
    exact ⟨call, t, trace, dest, mapped, ex, across.1.1, ret, len, answer, result, rfl, .refl⟩
  · exact fun a k span safe => (still _ _ span).trans (kept _ _ span safe)

end BtcLean.Impl.ISA.RV64.StackCopy
