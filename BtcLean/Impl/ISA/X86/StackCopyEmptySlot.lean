import BtcLean.Impl.ISA.X86.StackCopyRelocate

/-!
  # Copying an empty vector into an enlarged x86-64 stack

  After allocating the new array the helper reads the two source
  pointers. Equal pointers skip the payload allocation even when the
  original buffer has a nonzero capacity.

  Checked claims:
  * The linked helper zeros all three words in the appended slot.
  * The next instruction starts moving the preceding headers.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {r regs : Nat → Word} {f : Flags}
  {m heap : Memory} {base sp fs fresh beginPtr array ptr canary capacity : Word} {count : Nat}

private theorem first {permit : Word → Prop} {a : Word} {n : Nat}
    (h : UserSpan permit a 24) (bound : n ≤ 24) : UserSpan permit a n := by
  simpa using h.field 0 n (by omega)

private theorem clearFrame (m : Memory) (fresh : Word) :
    Framed m (cleared m fresh) fresh 24 := by
  unfold cleared
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

private theorem ends (m : Memory) (fresh : Word) :
    Framed m (storeLE 8 (storeLE 8 m (fresh + 16#64) 0) (fresh + 8#64) 0) fresh 24 := by
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The empty copy writes only the new slot and the length spill. -/
theorem copied_read {a : Word} {n : Nat} (unused : DisjointRead fresh 24 a n)
    (spill : DisjointRead (sp + 32#64) 8 a n) (m : Memory) :
    readLE (copied m sp fresh) a n = readLE m a n := by
  unfold copied
  rw [ends _ _ _ _ unused, spill.read_store, clearFrame _ _ _ _ unused]

/-- The appended slot holds three null pointers. -/
theorem copied_header (away : DisjointRead sp 112 fresh 24) (m : Memory) :
    Output.Header (copied m sp fresh) fresh 0 0 0 := by
  have safe := (away.storeField 32 8 (by decide)).field 0 8 (by decide)
  unfold copied Output.Header
  refine ⟨?_, Scan.read_eight .., ?_⟩
  · conv => lhs; arg 2; rw [← BitVec.add_zero fresh]
    simp (disch := decide) only [DisjointRead.read_field, safe.read_store, cleared, Scan.read_eight]
  · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact Scan.read_eight ..

/-- The saved frame, the capacity and the live bytes survive the two
writes made for an empty item. -/
theorem WaitingAt.copyNull (h : WaitingAt live sp canary capacity r m heap)
    (frame : Span live sp 120)
    (apart : ∀ {a : Word} {k : Nat}, Span live a k → DisjointRead fresh 24 a k) :
    WaitingAt live sp canary capacity r m (copied heap sp fresh) :=
  h.after frame fun _ _ span _ spill => copied_read (apart span) spill _

private theorem mapPair {a lo hi : Word}
    (mapped : Mapped base coreAMD64StackCopy m)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size)
    (write : UserSpan p.writable a 24) :
    Mapped base coreAMD64StackCopy (storeLE 8 (storeLE 8 m a lo) (a + 8) hi) :=
  Eval.mapStore (Eval.mapStore mapped ex (first write (by decide))) ex
    (Spend.xSlot write (by decide))

set_option maxHeartbeats 1500000 in
-- Check the initialization, the zero-length branch and the last two stores.
/-- With equal source pointers the linked helper installs the null
header at the insertion point and starts moving the old headers. -/
theorem beginNullMove (mapped : Mapped base coreAMD64StackCopy m)
    (stack : regs 4 = sp + 8) (pending : PendingAt beginPtr count r regs)
    (slot : readLE m (sp + 16#64) 8 = r 2)
    (dest : regs 0 = array) (atSlot : word (24 * count) + array = fresh)
    (access : UserSpan p.readable sp 112) (write : UserSpan p.writable sp 112)
    (source : UserSpan p.readable (r 2) 24) (space : UserSpan p.writable fresh 24)
    (item : readLE m (r 2 + 8) 8 = readLE m (r 2) 8)
    (apart : DisjointRead fresh 24 (r 2) 24)
    (more : 0 < count) (bound : count ≤ 1000)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 540, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 304 ∧ t.fsBase = fs ∧
      Moving sp beginPtr (beginPtr + word (24 * count)) array beginPtr array r t.regs ∧
      t.mem = copied m sp fresh) := by
  obtain ⟨bp, old, dst, off, left⟩ := pending
  x86_block mapped
  x86_block mapped
  simp only [stack, dest, off, zeroAdd, atSlot, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot, ← BitVec.add_assoc (word (24 * count)) array, atSlot]
  have tail := Spend.xSlot (off := 16#64) (n := 8) space (by decide)
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨Spend.xSlot source (by decide), first source (by decide), first space (by decide), ?_⟩
  have gap := apart.storeField 16 8 (by decide)
  have src : DisjointRead (fresh + 16#64) 8 (r 2) 8 := by
    simpa using gap.field 0 8 (by decide)
  have endPtr : DisjointRead (fresh + 16#64) 8 (r 2 + 8) 8 := gap.field 8 8 (by decide)
  rw [endPtr.read_store, src.read_store, item, BitVec.sub_self]
  have b := mapPair (lo := 0) (hi := 0) a ex space
  x86_block b
  x86_frame stack
  have spill := Spend.xSlot (off := 32#64) (n := 8) write (by decide)
  refine ⟨spill, ?_⟩
  have c := Eval.mapStore (v := 0) b ex spill
  x86_block c
  rw [ite_eq_left (by simp)]
  x86_block c
  simp only [zeroAdd]
  refine ⟨tail, ?_⟩
  have d := Eval.mapStore (v := 0) c ex tail
  x86_block d
  x86_block d
  simp only [zeroAdd]
  have middle := Spend.xSlot (off := 8#64) (n := 8) space (by decide)
  refine ⟨middle, ?_⟩
  have e := Eval.mapStore (v := 0) d ex middle
  x86_block e
  have diff : beginPtr + word (24 * count) ≠ beginPtr := by
    simpa [word] using Ne.symm (mt (Relocated.sameSlot beginPtr (Nat.zero_le _)
      (bound.trans (by decide))).mp more.ne)
  rw [left, old, ite_eq_right (by simp [diff])]
  x86_block e 304
  refine ⟨(ex.2 304 (by decide +kernel)).1, _, .refl, rfl, rfl,
    ⟨stack, bp, old, dst, left, rfl, old, rfl⟩, ?_⟩
  simp only [copied, cleared, BitVec.add_zero]

end BtcLean.Impl.ISA.X86.StackCopy
