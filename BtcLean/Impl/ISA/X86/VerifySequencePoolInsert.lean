import BtcLean.Impl.ISA.X86.VerifySequencePoolPaths

/-!
  # Following the actual header and payload replies

  The first and full-array insertions use the linked helper. The
  spare-capacity path bypasses it. In either case, only a payload
  request consumes the next indexed slot.

  Checked claims:
  * The first insertion receives the one-slot array and payload zero.
  * A later insertion preserves or doubles capacity, advancing the count once.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment separate interval)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open GetOp (UserPermit)
open Core.StackItems (Items withItems withRegion)
open Core.SequencePool
open VerifyWitness (sp low resume regs)
open Eval.Payload Eval.Payload.Sequence

set_option maxRecDepth 32768

variable {s t u : State} {keep : Word → Prop} {m out : Memory}
  {buf ptr array link stack base : Word} {n d cap count : Nat} {items : Items}

variable {old : Word} {next : Nat}

/-- The first stack insertion gets the first header array and payload slot. -/
theorem Supply.first (h : Supply s.mem 0)
    (via : Insertion permissions live respond (0 + coreAMD64EvalScriptBase)
      move low buf array ptr n s t) :
    array = Core.SequencePool.headers 1 ∧ ptr = Core.SequencePool.payload 0 ∧ Supply t.mem 1 := by
  obtain ⟨copied, before, ⟨data, ⟨mid, alloc, fill⟩, transfer⟩, path, _, last⟩ := via
  obtain ⟨slot, one⟩ := h.headers (count := 1) (by decide) alloc
  obtain ⟨addr, two⟩ := one.payload (by decide) (.inl rfl) fill
  exact ⟨slot, addr, (two.copied transfer).path (path.tail last)⟩

/-- A full-array helper doubles capacity, copies into the next
payload slot and releases the original allocation. -/
theorem Supply.grew (h : Supply s.mem d) (depth : d ≤ 1000)
    (via : FullCalls permissions keep respond 0 move low old array buf ptr d n s t) :
    array = Core.SequencePool.headers (2 * d) ∧ ptr = Core.SequencePool.payload d ∧
      Supply t.mem (d + 1) := by
  obtain ⟨moved, released, before, ⟨data, copied,
    ⟨mid, alloc, fill⟩, transfer, checked⟩, _, ⟨request, ⟨link, pc, _⟩, reply, _⟩,
    after, _, last⟩ := via
  rw [show 48 * d = 24 * (2 * d) by omega] at alloc
  obtain ⟨slot, one⟩ := h.headers (by omega) alloc
  obtain ⟨addr, two⟩ := one.payload depth (.inl rfl) fill
  have free := (((two.copied transfer).path checked).path link).delete pc reply
  exact ⟨slot, addr, free.path (after.tail last)⟩

private theorem doubled (h : Supply s.mem d) (depth : d ≤ 1000)
    (via : FullVia permissions keep respond 0 move sp low 0x6000 stack old array buf ptr d n s t) :
    array = Core.SequencePool.headers (2 * d) ∧ ptr = Core.SequencePool.payload d ∧
      Supply t.mem (d + 1) := by
  obtain ⟨call, back, path, _, via, done⟩ := via
  obtain ⟨slot, addr, after⟩ := (h.path path).grew depth via
  exact ⟨slot, addr, after.path done⟩

private theorem spare (h : Supply s.mem d) (depth : d ≤ 1000)
    (via : SpareCalls permissions keep respond 0 move sp buf ptr n s t) :
    ptr = Core.SequencePool.payload d ∧ Supply t.mem (d + 1) := by
  obtain ⟨mid, alloc, transfer⟩ := via
  obtain ⟨addr, after⟩ := h.payload depth (.inr rfl) alloc
  refine ⟨addr, ?_⟩
  unfold SpareViaCopy at transfer
  split at transfer
  · exact after.path transfer
  obtain ⟨back, copy, path⟩ := transfer
  exact (after.moved copy).path path

/-- The growth or in-place insertion returns the designated array and payload
and records one more payload. -/
theorem Supply.placed (h : Supply s.mem d) (depth : d ≤ 1000) (bound : count ≤ 2000)
    (prior : old = Core.SequencePool.headers count)
    (via : Placed permissions keep respond 0 move sp low 0x6000 stack old array buf ptr
      d count next n s t) :
    array = Core.SequencePool.headers next ∧ next ≤ 2000 ∧
      ptr = Core.SequencePool.payload d ∧ Supply t.mem (d + 1) := by
  unfold Placed at via
  split at via
  · obtain ⟨rfl, full⟩ := via
    obtain ⟨new, addr, ready⟩ := doubled h depth full
    exact ⟨new, by omega, addr, ready⟩
  obtain ⟨rfl, rfl, calls⟩ := via
  obtain ⟨addr, ready⟩ := spare h depth calls
  exact ⟨prior, bound, addr, ready⟩

/-- Appending at any legal prior depth preserves the indexed layout
and supplies the next payload at that depth's reserved address. -/
theorem Supply.added (h : Supply s.mem d) (depth : d ≤ 1000) (bound : count ≤ 2000)
    (prior : old = Core.SequencePool.headers count)
    (via : Added permissions keep respond 0 move sp low 0x6000 stack old array buf ptr
      d count next n s t) :
    array = Core.SequencePool.headers next ∧ next ≤ 2000 ∧
      ptr = Core.SequencePool.payload d ∧ Supply t.mem (d + 1) := by
  obtain ⟨u, placed, tail, _⟩ := via
  obtain ⟨array, bound, addr, ready⟩ := h.placed depth bound prior placed
  exact ⟨array, bound, addr, ready.path tail⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool
