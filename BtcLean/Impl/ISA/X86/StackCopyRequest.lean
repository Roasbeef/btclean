import BtcLean.Impl.ISA.X86.StackCopyData
import BtcLean.Impl.ISA.Core.Filled
import BtcLean.Impl.ISA.Direct

/-!
  # A second x86-64 allocation for a nonempty stack item

  The first allocation contains the insertion slot. The linked helper
  clears that slot and tests the difference of the source pointers.

  Checked claims:
  * The second request uses precisely the source length.
  * The header, saved registers and stack capacity survive the call.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}

private theorem front {permit : Word → Prop} {a : Word} {n : Nat}
    (h : UserSpan permit a 24) (bound : n ≤ 24) : UserSpan permit a n := by
  simpa using h.field 0 n (by omega)

private theorem mapPair {a lo hi : Word}
    (mapped : Mapped base coreAMD64StackCopy m)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size)
    (write : UserSpan p.writable a 24) :
    Mapped base coreAMD64StackCopy (storeLE 8 (storeLE 8 m a lo) (a + 8) hi) :=
  Eval.mapStore (Eval.mapStore mapped ex (front write (by decide))) ex
    (Spend.xSlot write (by decide))


/-- Across the second allocator, the saved registers name the old
stack range, the fresh allocation and its chosen insertion slot. -/
def AcquiredAt (r regs : Nat → Word) (beginPtr : Word) (count : Nat)
    (array fresh : Word) : Prop :=
  regs 5 = beginPtr + word (24 * count) ∧ regs 12 = beginPtr ∧ regs 13 = r 7 ∧
    regs 14 = fresh ∧ regs 3 = beginPtr + word (24 * count) ∧ regs 15 = array

/-- The allocator preserves both copies of the element pointer
and the registers holding the empty stack and destination. -/
def Acquired (r regs : Nat → Word) (fresh : Word) : Prop :=
  regs 5 = 0 ∧ regs 12 = 0 ∧ regs 13 = r 7 ∧ regs 14 = fresh ∧
    regs 3 = 0 ∧ regs 15 = fresh

/-- The constructor spills the source length before calling operator new. -/
def requested (m : Memory) (sp fresh base : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 (cleared m fresh) (sp + 32#64) (word n)) sp (base + 206)

set_option maxHeartbeats 1500000 in
-- Reduce the linked blocks from allocation return through the next call.
/-- A nonempty source of at most 520 bytes reaches the second
allocation with its length and exact return address. -/
theorem requestDataAt {beginPtr array limit : Word} {count : Nat}
    (mapped : Mapped base coreAMD64StackCopy m)
    (stack : regs 4 = sp + 8) (pending : PendingAt beginPtr count r regs)
    (slot : readLE m (sp + 16#64) 8 = r 2)
    (ptr : regs 0 = array) (atSlot : word (24 * count) + array = fresh)
    (access : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112)
    (source : UserSpan p.readable (r 2) 24) (dest : UserSpan p.writable fresh 24)
    (item : Output.Header m (r 2) buf (buf + word n) limit)
    (pos : 0 < n) (bound : n ≤ 520) (apart : DisjointRead fresh 24 (r 2) 24)
    (target : (base + 0x33d460).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 540, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x33d460 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = word n ∧
      AcquiredAt r t.regs beginPtr count array fresh ∧
      t.mem = requested m sp fresh base n) := by
  obtain ⟨bp, old, dst, off, left⟩ := pending
  x86_block mapped
  x86_block mapped
  simp only [stack, ptr, off, zeroAdd, atSlot, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot access (by decide), ?_⟩
  rw [slot, ← BitVec.add_assoc (word (24 * count)) array, atSlot]
  have tail := Spend.xSlot (off := 16#64) (n := 8) dest (by decide)
  refine ⟨tail, ?_⟩
  have a := Eval.mapStore (v := 0) mapped ex tail
  x86_block a
  simp only [zeroAdd, addZero]
  refine ⟨Spend.xSlot source (by decide), front source (by decide), front dest (by decide), ?_⟩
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
  have diff : buf + (word n + -buf) = word n := by
    rw [← BitVec.add_assoc, ← BitVec.sub_eq_add_neg, BitVec.add_comm buf, BitVec.add_sub_cancel]
  rw [diff]
  have c := Eval.mapStore (v := word n) b ex spill
  x86_block c
  have ne : buf + word n ≠ buf := by
    intro eq
    have same := congrArg (· - buf) eq
    rw [BitVec.add_comm buf, BitVec.add_sub_cancel, BitVec.sub_self] at same
    have h := Tokenizer.word_signed (by omega : n < 2 ^ 63)
    rw [same] at h
    simp at h
    omega
  rw [ite_eq_right (by simpa using ne)]
  x86_block c
  rw [BitVec.add_comm buf, BitVec.add_sub_cancel, Tokenizer.word_signed (by omega)]
  rw [ite_eq_right (by simp)]
  x86_block c
  x86_frame stack
  refine ⟨Spend.xSlot access (by decide), Spend.xSlot write (by decide), target, _, .refl,
    rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact BitVec.add_zero _
  · dsimp only
    rw [Scan.read_eight]
    rfl
  · simp (config := { decide := true }) only [AcquiredAt, put_apply, ↓reduceIte,
      bp, left, old, dst, and_true]
  · simp only [requested, cleared, BitVec.add_zero]
    rfl

/-- On the first insertion the slot starts at the new allocation. -/
theorem requestData (mapped : Mapped base coreAMD64StackCopy m)
    (stack : regs 4 = sp + 8) (pending : Pending r regs)
    (slot : readLE m (sp + 16#64) 8 = r 2)
    (ptr : regs 0 = fresh) (access : UserSpan p.readable sp 112)
    (write : UserSpan p.writable sp 112)
    (source : UserSpan p.readable (r 2) 24) (dest : UserSpan p.writable fresh 24)
    (item : Output.Header m (r 2) buf (buf + word n) (buf + word n))
    (pos : 0 < n) (bound : n ≤ 520) (apart : DisjointRead fresh 24 (r 2) 24)
    (target : (base + 0x33d460).toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64StackCopy.size) :
    CheckedArrives p ⟨base + 540, regs, f, m, fs⟩ (fun t =>
      t.pc = base + 0x33d460 ∧ t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 7 = word n ∧
      Acquired r t.regs fresh ∧ t.mem = requested m sp fresh base n) :=
  requestDataAt (beginPtr := 0) (count := 0) (array := fresh) mapped stack pending slot ptr
    (BitVec.zero_add _) access write source dest item pos bound apart target ex

end BtcLean.Impl.ISA.X86.StackCopy
