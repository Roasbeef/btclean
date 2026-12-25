import BtcLean.Impl.ISA.HeapTrail
import BtcLean.Impl.ISA.RangeOffsets
import BtcLean.Impl.ISA.X86.Slots
import BtcLean.Impl.ISA.X86.StackFrame

/-!
  # The stack during an exception on x86-64

  All stores of the constructor of `CScriptNum` lie at fixed distances from
  its stack pointer `q`.

  Checked claims:
  * Stores to listed slots keep the account of the storage, and words in
    other slots keep their values.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {S : Word × Nat}
  {base start m heap : Memory} {q o : Word} {mine news os zs : List (Word × Nat)} {k n : Nat}
  {vals : List (Word × Word)}

/-- Changes to other slots do not reach a slot. -/
theorem spots_clear (gap : ∀ z ∈ os, SlotsApart z (o, n)) : Clear (spots q os) (q + o) n :=
  Clear.apart (r := (q + o, n)) (List.forall_mem_map.mpr fun z mem => (gap z mem).spots)

/-- Stores to slots of the frame belong to the routine, and they stay within
the bound on the changes. -/
theorem StackFrame.stored {depth size : Nat} (frame : StackFrame S depth size q)
    (work : HeapWork H S base m mine k) (trail : HeapTrail H (spots q zs) start m news)
    (keep : Changes (spots q os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size)
    (inside : ∀ o ∈ os, ∃ z ∈ zs, (o.1 - z.1).toNat + o.2 ≤ z.2) :
    HeapWork H S base heap mine k ∧ HeapTrail H (spots q zs) start heap news := by
  refine ⟨frame.changes work keep fit, trail.changes keep (frame.owned work fit) fun r mem => ?_⟩
  obtain ⟨z, own, part⟩ := spots_parts inside r mem
  exact ⟨z, List.mem_append_left _ own, part⟩

/-- Saved words survive a library call. -/
theorem StackFrame.saved {depth size : Nat} {lo : Word} (frame : StackFrame S depth size q)
    (work : HeapWork H S base m mine k) (h : Slots m q vals) (keep : H.Keeps (spots q os) m heap)
    (gap : ∀ z ∈ os, SlotsApart z (lo, n)) (fit : (lo + BitVec.ofNat 64 depth).toNat + n ≤
      depth + size) (inside : ∀ v ∈ vals, (v.1 - lo).toNat + 8 ≤ n) : Slots heap q vals :=
  h.keeps keep (work.owned (r := (q + lo, n)) ⟨S, List.mem_cons_self, frame.slot lo n fit⟩)
    (spots_clear gap) inside

end BtcLean.Impl.ISA.X86.CheckSig
