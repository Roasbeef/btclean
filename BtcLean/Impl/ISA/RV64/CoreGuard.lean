import BtcLean.Impl.ISA.RV64.CoreStackFrame
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # The stack guard seen by one RV64 routine

  A routine loads the address of the stack guard from the global offset
  table, copies the guard to its frame and compares the two at the end.
  The table entry and the guard both lie outside the frame.

  Checked claims:
  * Every routine on the shared stack can read both words, and none of
    its own stores changes them.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)

/-- The two words that a routine reads for its stack check. The stack range
of the routine starts at `low` and has `size` bytes. -/
structure GuardSeen (p : Permissions) (m : Memory) (low : Word) (size : Nat)
    (cell guard : Word) : Prop where
  /-- The table entry can be read. -/
  slotRead : DataAccess p.readable guardSlot 8
  /-- The table entry points to the guard. -/
  slot : readLE m guardSlot 8 = cell
  /-- The table entry is outside the stack range. -/
  slotGap : DisjointRead low size guardSlot 8
  /-- The guard can be read. -/
  read : DataAccess p.readable cell 8
  /-- The value of the guard. -/
  value : readLE m cell 8 = guard
  /-- The guard is outside the stack range. -/
  gap : DisjointRead low size cell 8

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {cell sp : Word} {mine : List (Word × Nat)} {k depth size : Nat}

/-- A part of the stack range still sees the guard after stores to that
range. -/
theorem GuardSeen.step {heap : Memory} {low inner guard : Word} {n i : Nat}
    {rs : List (Word × Nat)} (h : GuardSeen p m low n cell guard) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Part r (low, n)) (part : Part (inner, i) (low, n)) :
    GuardSeen p heap inner i cell guard := by
  have away {a : Word} (gap : DisjointRead low n a 8) : Clear rs a 8 :=
    .apart (r := (a, 8)) fun r mem => (Apart.of_reads (r := (a, 8)) gap).mono (own r mem)
  have inside {a : Word} (gap : DisjointRead low n a 8) : DisjointRead inner i a 8 :=
    ((Apart.of_reads (r := (a, 8)) gap).mono part).reads
  exact ⟨h.slotRead, (keep.read (away h.slotGap)).trans h.slot, inside h.slotGap, h.read,
    (keep.read (away h.gap)).trans h.value, inside h.gap⟩

/-- A routine on the shared stack sees the guard of the session. -/
theorem StackFrame.seen (h : StackFrame S depth size sp) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) :
    GuardSeen p m (sp - BitVec.ofNat 64 depth) (depth + size) cell (readLE base cell 8) :=
  ⟨ses.slotRead, ses.slot work, h.guardSlot ses, ses.tls, ses.canary work, h.guard ses⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
