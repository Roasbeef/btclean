import BtcLean.Impl.ISA.RV64.CoreHeapCall
import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # The frame of one RV64 routine on a shared stack

  A routine with stack pointer `sp` writes `size` bytes above it and
  `depth` bytes below it for its calls. Both parts lie on the stack that
  all routines of a signature check share.

  Checked claims:
  * Slots at fixed offsets can be accessed and belong to the storage in
    use.
  * A callee's frame fits below its caller's stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open StackBlock (spots)

/-- The part of the shared stack `S` that belongs to a routine. -/
structure StackFrame (S : Word × Nat) (depth size : Nat) (sp : Word) : Prop where
  /-- The stack pointer has the alignment of the calling convention. -/
  aligned : sp.toNat % 16 = 0
  /-- The frame lies on the stack. -/
  inside : Part (sp - BitVec.ofNat 64 depth, depth + size) S

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell sp : Word} {mine os : List (Word × Nat)} {k depth size : Nat}

/-- Every slot of the frame can be read and written. -/
theorem StackFrame.room (h : StackFrame S depth size sp) (ses : Session p H lib S base cell) :
    Room p depth size 0 sp :=
  ⟨h.aligned, (ses.stack h.inside).1, (ses.stack h.inside).2⟩

/-- Every listed slot is part of the shared stack. -/
theorem StackFrame.slots (h : StackFrame S depth size sp)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    ∀ q ∈ spots sp os, Part q S := by
  intro q mem
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  have := Part.at_ (s := (sp - BitVec.ofNat 64 depth, depth + size))
    (o.1 + BitVec.ofNat 64 depth) o.2 (fit o own)
  rw [BitVec.add_comm o.1, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  exact this.trans h.inside

/-- One slot is part of the shared stack. -/
theorem StackFrame.slot (h : StackFrame S depth size sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 depth).toNat + n ≤ depth + size) : Part (sp + o, n) S :=
  h.slots (os := [(o, n)]) (by simpa using fit) _ (by simp [spots])

/-- The guard is not in the frame. -/
theorem StackFrame.guard (h : StackFrame S depth size sp) (ses : Session p H lib S base cell) :
    DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) cell 8 :=
  (ses.away.mono h.inside).reads

/-- The pointer to the guard is not in the frame. -/
theorem StackFrame.guardSlot (h : StackFrame S depth size sp)
    (ses : Session p H lib S base cell) :
    DisjointRead (sp - BitVec.ofNat 64 depth) (depth + size) CoreSpend.guardSlot 8 :=
  (ses.slotAway.mono h.inside).reads

/-- Stores to listed slots keep the storage intact. -/
theorem StackFrame.changes (h : StackFrame S depth size sp)
    (work : HeapWork H S base m mine k) (keep : Changes (spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    HeapWork H S base heap mine k :=
  work.changes keep fun q mem => ⟨S, List.mem_cons_self, h.slots fit q mem⟩

/-- The listed slots are in use. -/
theorem StackFrame.owned (h : StackFrame S depth size sp) (work : HeapWork H S base m mine k)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    ∀ q ∈ spots sp os, H.Owned m q.1 q.2 := fun q mem =>
  work.owned ⟨S, List.mem_cons_self, h.slots fit q mem⟩

/-- The frame of a callee whose body has the stack pointer `inner`. The
bytes between the two pointers hold its saved registers and its locals. -/
theorem StackFrame.callee {inner : Word} {taken low : Nat} (h : StackFrame S depth size sp)
    (at_ : sp = inner + BitVec.ofNat 64 taken) (even : taken % 16 = 0)
    (fit : low + taken ≤ depth) (small : depth < 2 ^ 64) : StackFrame S low taken inner := by
  have al := h.aligned
  constructor
  · rw [at_, BitVec.toNat_add, BitVec.toNat_ofNat] at al
    omega
  · refine Part.trans ?_ h.inside
    have := Part.at_ (s := (sp - BitVec.ofNat 64 depth, depth + size))
      (BitVec.ofNat 64 (depth - taken - low)) (low + taken) (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have eq : sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (depth - taken - low) =
        inner - BitVec.ofNat 64 low := by
      have split : BitVec.ofNat 64 depth = BitVec.ofNat 64 (depth - taken - low) +
          BitVec.ofNat 64 low + BitVec.ofNat 64 taken := by
        rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1
        omega
      rw [at_, split]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub]
      omega
    rwa [eq] at this

end BtcLean.Impl.ISA.RV64.CoreSpend
