import BtcLean.Impl.ISA.HeapUnits

/-!
  # The storage of long pushes

  The reader of the interpreter asks for storage for the payload of a push. A
  payload of at most 56 KiB takes one unit of the room, and a longer one takes
  more. The size of the script bounds the additional units of all pushes.

  Checked claims:
  * A script of at most 57,344 bytes needs no additional unit.
  * The additional units of the first push and of the rest are at most those
    of the script.
-/

namespace BtcLean.Impl.ISA.Spend

variable {n m size : Nat}

/-- The additional units for the payloads in a script of `size` bytes. -/
def longPushes (size : Nat) : Nat := size / 57345

/-- A short script needs none. -/
theorem longPushes_short (short : size ≤ 57344) : longPushes size = 0 := by
  unfold longPushes
  omega

/-- The bound for the first payload and the rest of the script. -/
theorem longPushes_token (fit : n + m ≤ size) :
    longPushes m + units n ≤ longPushes size + 1 := by
  unfold longPushes units
  omega

end BtcLean.Impl.ISA.Spend
