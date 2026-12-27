import BtcLean.Impl.ISA.SavedStackImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.X86.GoEnter
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The runtime call of btcd's SHA-256 digest on x86-64

  With a nil prefix the Sum method asks growslice for a new slice of 32 bytes. That is the only
  call of the hash functions that leaves their own code. This module states what it does.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The library gives a new slice for an append of 32 bytes to a nil slice, if there is room.
The new bytes are not specified, because the caller overwrites them. -/
def GrowsHash (p : Permissions) (lib : Library) (H : GoHeap) : Prop :=
  ∀ s : State, s.pc = btcdAMD64GrowSliceBase → s.regs 46 = 0 ∧ s.regs 47 = 0 →
    s.regs 3 = 32 → s.regs 1 = 0 → s.regs 6 = btcdAMD64ByteTypeBase →
    H.charge 32 ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ (t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48) ∧
      t.regs 3 = 32 ∧ (32 ≤ (t.regs 1).toNat ∧ (t.regs 1).toNat < 2 ^ 63) ∧
      New p H (t.regs 0) 32 s.mem t.mem ∧
      (∀ x, ¬p.writable x → ¬H.records x → t.mem x = s.mem x) ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 40)] (H.charge 32) s.mem t.mem

end BtcLean.Impl.ISA.X86
