import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.StackRoom

/-!
  # Reading a frame through earlier stores

  A frame slot is read long after other slots were written. The offsets
  alone decide which stores a read can skip.

  Checked claims:
  * A read skips a store to a disjoint slot, with or without an offset.
  * A read outside the routine's stack skips every store to it.
  * A slot reads back the value stored last.
  * A chain of stores to the stack changes only the stack.
-/

namespace BtcLean.Impl.ISA.X86.StackReads

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)

variable {m : Memory} {sp a v : Word} {k n depth size : Nat}

/-- Both slots have an offset. -/
theorem skip (o q : Word) (h : ∀ i : Fin n, k ≤ (q + BitVec.ofNat 64 i.val - o).toNat) :
    readLE (storeLE k m (sp + o) v) (sp + q) n = readLE m (sp + q) n :=
  (DisjointRead.atOffsets sp h).read_store m v

/-- The stored slot is the one at the stack pointer. -/
theorem skipTop (q : Word) (h : ∀ i : Fin n, k ≤ (q + BitVec.ofNat 64 i.val - 0).toNat) :
    readLE (storeLE k m sp v) (sp + q) n = readLE m (sp + q) n := by
  simpa using skip (m := m) (sp := sp) (v := v) 0 q h

/-- The slot read is the one at the stack pointer. -/
theorem topSkips (o : Word) (h : ∀ i : Fin n, k ≤ (0 + BitVec.ofNat 64 i.val - o).toNat) :
    readLE (storeLE k m (sp + o) v) sp n = readLE m sp n := by
  simpa using skip (m := m) (sp := sp) (v := v) o 0 h

/-- A slot in the routine's stack is apart from a range outside it. -/
theorem foreign (away : DisjointRead (sp - BitVec.ofNat 64 depth) size a n) (o : Word)
    (fit : (o + BitVec.ofNat 64 depth).toNat + k ≤ size) :
    readLE (storeLE k m (sp + o) v) a n = readLE m a n := by
  have gap := away.storeField (o + BitVec.ofNat 64 depth).toNat k fit
  rw [show sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (o + BitVec.ofNat 64 depth).toNat =
    sp + o by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_comm o, ← BitVec.add_assoc (-BitVec.ofNat 64 depth), BitVec.add_left_neg,
        BitVec.zero_add]] at gap
  exact gap.read_store m v

/-- So is the slot at the stack pointer. -/
theorem foreignTop (away : DisjointRead (sp - BitVec.ofNat 64 depth) size a n)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + k ≤ size) :
    readLE (storeLE k m sp v) a n = readLE m a n := by
  simpa using foreign (m := m) (v := v) away 0 fit

/-- A store to a field of an object outside the stack keeps every slot. -/
theorem beyond {b : Word} {w : Nat} (away : DisjointRead b w (sp - BitVec.ofNat 64 depth) size)
    (i o : Word) (fit : i.toNat + k ≤ w) (fit' : (o + BitVec.ofNat 64 depth).toNat + n ≤ size) :
    readLE (storeLE k m (b + i) v) (sp + o) n = readLE m (sp + o) n := by
  have gap := (away.storeField i.toNat k fit).field (o + BitVec.ofNat 64 depth).toNat n fit'
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
    show sp - BitVec.ofNat 64 depth + BitVec.ofNat 64 (o + BitVec.ofNat 64 depth).toNat =
    sp + o by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.add_comm o, ← BitVec.add_assoc (-BitVec.ofNat 64 depth), BitVec.add_left_neg,
        BitVec.zero_add]] at gap
  exact gap.read_store m v

/-- So does a store to its first field. -/
theorem beyondTop {b : Word} {w : Nat}
    (away : DisjointRead b w (sp - BitVec.ofNat 64 depth) size) (o : Word) (fit : k ≤ w)
    (fit' : (o + BitVec.ofNat 64 depth).toNat + n ≤ size) :
    readLE (storeLE k m b v) (sp + o) n = readLE m (sp + o) n := by
  simpa using beyond (m := m) (v := v) away 0 o (by simpa using fit) fit'

/-- A full slot reads back its value. -/
theorem eight (m : Memory) (a v : Word) : readLE (storeLE 8 m a v) a 8 = v :=
  Scan.read_eight m a v

/-- A half slot reads back the low half of its value. -/
theorem four (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32 ∨ 32 ≤ i := by omega
  rcases cases with h | h | h | h | h <;> simp <;> grind

/-- A byte slot reads back the low byte of its value. -/
theorem one (m : Memory) (a v : Word) :
    readLE (storeLE 1 m a v) a 1 = (v.truncate 8).zeroExtend 64 := by
  simp [readLE, storeLE]

/-- The upper half of a cleared slot is zero. -/
theorem cleared (m : Memory) (sp o : Word) :
    readLE (storeLE 8 m (sp + o) 0#64) (sp + (o + 4#64)) 4 = 0#64 := by
  have addr (i : Nat) : sp + (o + 4#64) + BitVec.ofNat 64 i - (sp + o) =
      4#64 + BitVec.ofNat 64 i := by
    rw [← BitVec.add_assoc, BitVec.add_assoc (sp + o), BitVec.add_comm (sp + o),
      BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]

variable {heap : Memory} {rs : List (Word × Nat)}

/-- One more store to the routine's stack changes nothing else. -/
theorem changes (h : Changes rs m heap) (own : (sp - BitVec.ofNat 64 depth, size) ∈ rs)
    (o : Word) (fit : (o + BitVec.ofNat 64 depth).toNat + k ≤ size) :
    Changes rs m (storeLE k heap (sp + o) v) := by
  refine h.trans (Changes.store own fit ?_ heap v)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm o, ← BitVec.add_assoc (-BitVec.ofNat 64 depth), BitVec.add_left_neg,
    BitVec.zero_add]

/-- So does a store at the stack pointer. -/
theorem changesTop (h : Changes rs m heap) (own : (sp - BitVec.ofNat 64 depth, size) ∈ rs)
    (fit : (0 + BitVec.ofNat 64 depth).toNat + k ≤ size) :
    Changes rs m (storeLE k heap sp v) := by
  simpa using changes (v := v) h own 0 fit

variable {os : List (Word × Nat)}

/-- One more store to a listed slot changes nothing else. -/
theorem spot (h : Changes (StackBlock.spots sp os) m heap) (o : Word)
    (fit : ∃ r ∈ os, (o - r.1).toNat + k ≤ r.2) :
    Changes (StackBlock.spots sp os) m (storeLE k heap (sp + o) v) := by
  obtain ⟨r, mem, fits⟩ := fit
  exact h.trans (StackBlock.spotStore mem fits heap v)

/-- So does a store at the stack pointer. -/
theorem spotTop (h : Changes (StackBlock.spots sp os) m heap)
    (fit : ∃ r ∈ os, (0 - r.1).toNat + k ≤ r.2) :
    Changes (StackBlock.spots sp os) m (storeLE k heap sp v) := by
  simpa using spot (v := v) h 0 fit

/-- A store to a field changes only its object. -/
theorem field (h : Changes [(a, n)] m heap) (o : Word) (fit : o.toNat + k ≤ n) :
    Changes [(a, n)] m (storeLE k heap (a + o) v) :=
  h.trans (.store (List.mem_singleton.mpr rfl) fit (by simp) heap v)

/-- So does a store to the first field. -/
theorem fieldTop (h : Changes [(a, n)] m heap) (fit : k ≤ n) :
    Changes [(a, n)] m (storeLE k heap a v) := by
  simpa using field (v := v) h 0 (by simpa using fit)

end BtcLean.Impl.ISA.X86.StackReads
