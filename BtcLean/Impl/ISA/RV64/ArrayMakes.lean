import BtcLean.Impl.ISA.RV64.GoType

/-!
  # The allocator for one array type on RV64

  chainhash.HashB takes an array of 32 bytes from the heap. This module states
  what runtime.newobject does for the type of such an array.

  Checked claims:
  * The allocator contract of the Go types covers their arrays.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.SpendImages

/-- The allocator returns a new array of `wide` bytes for the type at `type`. -/
def ArrayMakes (p : Permissions) (lib : Library) (H : GoHeap) (type : Word × Array (BitVec 8))
    (wide depth : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State),
    GoEnter p H depth 16 btcdRV64NewObjectBase btcdRV64NewObject I start s →
    s.regs 10 = type.1 → Constant p I s.mem type → H.charge wide ≤ H.room s.mem →
    Answers lib s (GoType.Made p H wide s)

/-- The allocator contract of the Go types covers their arrays. -/
theorem GoType.Makes.array {p : Permissions} {lib : Library} {H : GoHeap} {depth : Nat}
    (makes : GoType.Makes p lib H depth) (k : GoType) :
    ArrayMakes p lib H (k.base, k.image) k.size depth := fun I start s enter type desc room =>
  makes k I start s enter type desc.2.2 desc.1 room

end BtcLean.Impl.ISA.RV64
