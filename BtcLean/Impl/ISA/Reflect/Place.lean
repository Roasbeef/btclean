import BtcLean.Impl.ISA.Reflect.Result
import BtcLean.Impl.ISA.Reflect.Shape

/-!
  # The range and offset of a memory access

  The search for the range of an access also tests the bounds, the alignment
  and the permission.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- A position inside one of the ranges of a run. -/
structure Place where
  /-- The number of the range. -/
  range : Nat
  /-- The offset from its first byte. -/
  offset : Nat
  deriving Repr, Inhabited

namespace Place

/-- Search the ranges for an access of `width` bytes at an offset from a base. -/
def find (base off width : Nat) (write : Bool) : Nat → List Shape → Result Place
  | _, [] => .fail 6
  | i, s :: rest => match s.base.beq base && Nat.ble s.offset off &&
      Nat.ble (off + width) (s.offset + s.size) with
    | true => match (s.align % width).beq 0 && ((off - s.offset) % width).beq 0 &&
        (s.writable || !write) with
      | true => .ok ⟨i, off - s.offset⟩
      | false => .fail 7
    | false => find base off width write (i + 1) rest

end Place

end BtcLean.Impl.ISA.Reflect
