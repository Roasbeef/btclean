import BtcLean.Impl.ISA.X86.StackCopyEntry
import BtcLean.Impl.ISA.Core.Install

/-!
  # Copying the first empty vector onto the x86-64 interpreter stack

  The helper clears the new header, computes the source length and
  skips allocating a payload when the two source pointers are equal.
  The empty stack needs neither relocation nor a delete.

  Checked claims:
  * The first insertion installs one element with three null pointers.
  * The stack has length and capacity one.
  * Writes stay within the stack header, allocation and one private spill.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m : Memory}
  {base sp fs fresh a : Word}

/-- The helper zeroes all three pointers before testing the length. -/
def cleared (m : Memory) (fresh : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (fresh + 16#64) 0) (fresh + 0#64) 0) (fresh + 8) 0

/-- The empty copy spills a zero length and sets both end pointers to null. -/
def copied (m : Memory) (sp fresh : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (cleared m fresh) (sp + 32#64) 0)
    (fresh + 16#64) 0) (fresh + 8#64) 0

/-- The stack acquires one empty item and has no spare capacity. -/
def result (m : Memory) (sp stack fresh : Word) : Memory :=
  Output.install (copied m sp fresh) stack fresh 24

private theorem clearFrame (m : Memory) (fresh : Word) :
    Framed m (cleared m fresh) fresh 24 := by
  unfold cleared
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem ends (m : Memory) (fresh : Word) :
    Framed m (storeLE 8 (storeLE 8 m (fresh + 16#64) 0) (fresh + 8#64) 0) fresh 24 := by
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- All writes avoid reads disjoint from the three written regions. -/
theorem result_read {stack : Word} {n : Nat} (outside : DisjointRead stack 24 a n)
    (unused : DisjointRead fresh 24 a n) (spill : DisjointRead (sp + 32#64) 8 a n)
    (m : Memory) : readLE (result m sp stack fresh) a n = readLE m a n := by
  unfold result copied
  rw [Output.install_frame _ _ _ _ _ _ outside, ends _ _ _ _ unused, spill.read_store,
    clearFrame _ _ _ _ unused]

/-- The stack points to one empty vector and has no remaining capacity. -/
theorem headers {stack : Word} (room : DisjointRead stack 24 fresh 24)
    (away : DisjointRead sp 112 fresh 24) (m : Memory) :
    Output.Header (result m sp stack fresh) fresh 0 0 0 ∧
    Output.Header (result m sp stack fresh) stack fresh (fresh + 24) (fresh + 24) := by
  have put := Output.install_frame (copied m sp fresh) stack fresh 24
  refine ⟨VectorFrame.header put room ?_, Output.install_header ..⟩
  have safe := (away.storeField 32 8 (by decide)).field 0 8 (by decide)
  unfold copied Output.Header
  refine ⟨?_, Scan.read_eight .., ?_⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero fresh]
    simp (disch := decide) only [DisjointRead.read_field, safe.read_store, cleared, Scan.read_eight]
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight ..

private theorem first {permit : Word → Prop} {a : Word} {n : Nat}
    (h : UserSpan permit a 24) (bound : n ≤ 24) : UserSpan permit a n := by
  simpa using h.field 0 n (by omega)

private theorem mapPair {a lo hi : Word}
    (mapped : Mapped base coreAMD64StackCopy m)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size)
    (write : UserSpan p.writable a 24) :
    Mapped base coreAMD64StackCopy (storeLE 8 (storeLE 8 m a lo) (a + 8) hi) :=
  Eval.mapStore (Eval.mapStore mapped ex (first write (by decide))) ex
    (Spend.xSlot write (by decide))

set_option maxHeartbeats 1500000 in
-- Check the initialization, zero-length branch and final three stores.
/-- The linked continuation clears the new item, observes the empty
source and installs the one-element stack without a second allocation. -/
theorem insert (mapped : Mapped base coreAMD64StackCopy m)
    (stack : regs 4 = sp + 8) (pending : Pending r regs)
    (slot : readLE m (sp + 16#64) 8 = r 2) (cap : readLE m (sp + 24#64) 8 = 1)
    (ptr : regs 0 = fresh) (access : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112) (output : UserSpan p.writable (r 7) 24)
    (source : UserSpan p.readable (r 2) 24) (dest : UserSpan p.writable fresh 24)
    (item : Output.Header m (r 2) 0 0 0)
    (away : DisjointRead sp 112 fresh 24) (apart : DisjointRead fresh 24 (r 2) 24)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 540, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 458 ∧ t.fsBase = fs ∧ t.regs 4 = sp + 8 ∧
      t.mem = result m sp (r 7) fresh) := by
  obtain ⟨bp, old, dst, off, left⟩ := pending
  x86_block mapped
  x86_block mapped
  simp only [stack, ptr, off, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot]
  have tail := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨Spend.xSlot source (by decide), first source (by decide), first dest (by decide), ?_⟩
  have gap := apart.storeField 16 8 (by decide)
  have src : DisjointRead (fresh + 16#64) 8 (r 2) 8 := by
    simpa using gap.field 0 8 (by decide)
  have endPtr : DisjointRead (fresh + 16#64) 8 (r 2 + 8) 8 := gap.field 8 8 (by decide)
  rw [endPtr.read_store, src.read_store, item.2.1, item.1]
  have b := mapPair (lo := 0) (hi := 0) a ex dest
  x86_block b
  x86_frame stack
  have spill := Spend.xSlot (off := 32#64) (n := 8) write (by decide)
  refine ⟨spill, ?_⟩
  have c := Eval.mapStore (v := 0) b ex spill
  x86_block c
  x86_block c
  simp only [zeroAdd]
  refine ⟨tail, ?_⟩
  have d := Eval.mapStore (v := 0) c ex tail
  x86_block d
  x86_block d
  simp only [zeroAdd]
  have middle := Spend.xSlot (off := 8#64) (n := 8) dest (by decide)
  refine ⟨middle, ?_⟩
  have e := Eval.mapStore (v := 0) d ex middle
  x86_block e
  rw [left, old, ite_eq_left (by decide)]
  x86_block e
  x86_block e
  rw [left, bp, ite_eq_left (by decide)]
  x86_block e
  rw [old, ite_eq_left (by decide)]
  x86_block e
  simp only [dst, zeroAdd, addZero, stack, BitVec.add_assoc, BitVec.reduceAdd]
  have head := first (n := 8) output (by decide)
  have dstMid := Spend.xSlot (off := 8#64) (n := 8) output (by decide)
  have dstEnd := Spend.xSlot (off := 16#64) (n := 8) output (by decide)
  refine ⟨Spend.xSlot access (by decide), head, ?_⟩
  have capacity : readLE (copied m sp fresh) (sp + 24#64) 8 = 1 := by
    have separate := away.flip.field 24 8 (by decide)
    unfold copied
    rw [ends _ _ _ _ separate, DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
      clearFrame _ _ _ _ separate, cap]
  simp only [copied, cleared, BitVec.add_zero] at capacity
  rw [capacity]
  have g := Eval.mapStore (v := fresh) e ex head
  x86_block g
  simp only [dst, zeroAdd]
  refine ⟨dstMid, ?_⟩
  have h := Eval.mapStore (v := fresh + 24) g ex dstMid
  x86_block h
  simp only [dst, zeroAdd]
  refine ⟨dstEnd, ?_⟩
  have bound : 458 < coreAMD64StackCopy.size := by decide +kernel
  refine ⟨(ex.2 458 bound).1, _, .refl, rfl, rfl, ?_, ?_⟩
  · exact stack
  · simp only [result, copied, cleared, BitVec.add_zero]
    rfl

end BtcLean.Impl.ISA.X86.StackCopy
