import BtcLean.Impl.ISA.RV64.ShaCalls

/-!
  # The SHA-256 calls of the wire writers on RV64

  btcd's wire writers test the error of every write. The Write method of a
  SHA-256 digest never returns an error.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.ISA.SpendImages

/-- The library serves the SHA-256 calls, and Write returns a nil error. -/
structure ShaWrites (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop
    extends ShaCalls p lib H depth fee where
  /-- Both words of the error are zero. -/
  silent : ∀ s t, s.pc = btcdRV64ShaWriteBase → lib.reply s t → t.regs 11 = 0 ∧ t.regs 12 = 0

end BtcLean.Impl.ISA.RV64
