import BtcLean.Impl.ISA.HeapWork
import BtcLean.Impl.ISA.X86.StackReads

/-!
  # The saved words of a frame

  A routine spills registers in its prologue and reads them back in its
  epilogue. A list of offsets and values describes them all at once.

  Checked claims:
  * The words survive every step that leaves their range alone.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)

/-- Each listed offset from `sp` holds its value. -/
def Slots (m : Memory) (sp : Word) (vals : List (Word × Word)) : Prop :=
  ∀ v ∈ vals, readLE m (sp + v.1) 8 = v.2

variable {m heap : Memory} {sp lo : Word} {vals : List (Word × Word)} {rs : List (Word × Nat)}
  {ok : Word → Prop} {H : Heap ok} {n : Nat}

/-- A saved word lies in the range that holds all of them. -/
private theorem slot_at {o : Word} : sp + lo + BitVec.ofNat 64 (o - lo).toNat = sp + o := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm lo,
    BitVec.sub_add_cancel]

/-- Changes outside the range keep the words. -/
theorem Slots.changes (h : Slots m sp vals) (keep : Changes rs m heap)
    (gap : Clear rs (sp + lo) n) (fit : ∀ v ∈ vals, (v.1 - lo).toNat + 8 ≤ n) :
    Slots heap sp vals := fun v mem =>
  (keep.read (slot_at (sp := sp) (lo := lo) ▸ gap.field _ 8 (fit v mem))).trans (h v mem)

/-- So do storage calls. -/
theorem Slots.keeps (h : Slots m sp vals) (keep : H.Keeps rs m heap)
    (own : H.Owned m (sp + lo) n) (gap : Clear rs (sp + lo) n)
    (fit : ∀ v ∈ vals, (v.1 - lo).toNat + 8 ≤ n) : Slots heap sp vals := fun v mem =>
  (keep.read (slot_at (sp := sp) (lo := lo) ▸ own.field _ 8 (fit v mem))
    (slot_at (sp := sp) (lo := lo) ▸ gap.field _ 8 (fit v mem))).trans (h v mem)

end BtcLean.Impl.ISA.X86
