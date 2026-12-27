import BtcLean.Impl.ISA.GoShared
import BtcLean.Impl.ISA.RV64.GoEnter

/-!
  # A new place in the map of btcd's signature cache on RV64

  An assignment to a Go map returns the place of the value, and the caller
  stores the value there. The caller holds the lock of the cache, so no other
  goroutine uses the place at that time.

  Checked claims:
  * The place lies outside the frame of every routine.
-/

namespace BtcLean.Impl.ISA.RV64.SigCache

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The place at `a` for the 48 bytes of a new entry. -/
structure Slot (p : Permissions) (H : GoHeap) (a : Word) : Prop where
  /-- It is aligned. -/
  aligned : a.toNat % 8 = 0
  /-- It can be read. -/
  read : Span p.readable a 48
  /-- It can be written. -/
  write : Span p.writable a 48
  /-- No routine relies on its bytes. -/
  shared : Shared p writerAssert H a 48

/-- The place lies outside every frame, because a routine relies on its own
frame. -/
theorem Slot.far {p : Permissions} {H : GoHeap} {a sp g : Word} {D top : Nat} {I : Word → Prop}
    {start m : Memory} (slot : Slot p H a) (f : GoFrame p H ⟨sp, D, top⟩ g I start m) (i : Nat)
    (lt : i < 48) : top ≤ (a + word i - sp).toNat := by
  by_contra near
  have safe := (f.slot (off := 0) (k := top) (Nat.zero_add _).le).2 _ (Nat.lt_of_not_le near)
  rw [show (⟨sp, D, top⟩ : StackArea).sp + word 0 = sp from BitVec.add_zero _, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.add_comm sp, BitVec.sub_add_cancel] at safe
  exact slot.shared.free lt safe

end BtcLean.Impl.ISA.RV64.SigCache
