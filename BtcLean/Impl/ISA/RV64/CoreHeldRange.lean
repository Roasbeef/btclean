import BtcLean.Impl.ISA.RV64.CoreHeapLibrary
import BtcLean.Impl.ISA.StackBlock

/-!
  # The ranges that an outer caller holds on RV64

  The caller of a signature check owns the checker, the transaction and the
  constants. They lie outside the stack that all routines share.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- A readable byte that the caller owns. -/
def Held (p : Permissions) (H : Heap (Data p)) (base : Memory) (x : Word) : Prop :=
  p.readable x ∧ H.taken base x

/-- A range that the caller owns outside the shared stack. -/
abbrev HeldRange (p : Permissions) (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (a : Word) (n : Nat) : Prop :=
  StackBlock.Foreign (Held p H base) (0#64, S.2) S.1 a n

end BtcLean.Impl.ISA.RV64.CoreSpend
