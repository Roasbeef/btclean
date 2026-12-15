import BtcLean.Impl.Btcd.RiscV.Text
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.LegacyImages

/-!
  # The btcd SINGLE allocation type on both architectures

  The 64-bit Go ABI stores the element pointer and array length
  after the common type prefix. Read both the array descriptor
  and the descriptor at its element address from the mapped memory.

  Checked claims:
  * For SINGLE without a matching output, the RV64 and x86-64
    type arguments describe 32-byte arrays with no pointers in the allocated object.
  * Each array names the byte type from the same linked executable.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

/-- The two pinned Go allocation descriptors agree on the size,
layout and identity of the elements of a [32]byte object. -/
structure SingleInfo (m : Memory) (typ elem : Word) : Prop where
  /-- The object occupies 32 bytes. -/
  size : readLE m typ 8 = 32
  /-- The array contains no pointers. -/
  ptrs : readLE m (typ + 8) 8 = 0
  /-- The array has byte alignment. -/
  align : readLE m (typ + 21) 1 = 1
  /-- The pinned kind byte encodes an array. -/
  kind : readLE m (typ + 23) 1 = 17
  /-- The element pointer identifies the pinned byte descriptor. -/
  element : readLE m (typ + 48) 8 = elem
  /-- The array has 32 elements. -/
  length : readLE m (typ + 64) 8 = 32
  /-- Each element occupies one byte. -/
  byteSize : readLE m elem 8 = 1
  /-- The element type has no pointers. -/
  bytePtrs : readLE m (elem + 8) 8 = 0
  /-- Elements have byte alignment. -/
  byteAlign : readLE m (elem + 21) 1 = 1
  /-- The pinned element kind byte encodes uint8. -/
  byteKind : readLE m (elem + 23) 1 = 8

variable {m : Memory}

/-- The mapped RV64 type images identify the allocation as [32]byte. -/
theorem SingleInfo.rv64
    (array : Text.Mapped btcdRV64SingleTypeBase btcdRV64SingleType m)
    (byte : Text.Mapped btcdRV64ByteTypeBase btcdRV64ByteType m) :
    SingleInfo m btcdRV64SingleTypeBase btcdRV64ByteTypeBase := by
  have a := Text.readText (by decide +kernel) array
  have b := Text.readText (by decide +kernel) byte
  exact ⟨(a 0 8 (by decide +kernel)).trans (by decide +kernel),
    (a 8 8 (by decide +kernel)).trans (by decide +kernel),
    (a 21 1 (by decide +kernel)).trans (by decide +kernel),
    (a 23 1 (by decide +kernel)).trans (by decide +kernel),
    (a 48 8 (by decide +kernel)).trans (by decide +kernel),
    (a 64 8 (by decide +kernel)).trans (by decide +kernel),
    (b 0 8 (by decide +kernel)).trans (by decide +kernel),
    (b 8 8 (by decide +kernel)).trans (by decide +kernel),
    (b 21 1 (by decide +kernel)).trans (by decide +kernel),
    (b 23 1 (by decide +kernel)).trans (by decide +kernel)⟩

/-- The mapped x86-64 type images identify the allocation as [32]byte. -/
theorem SingleInfo.amd64
    (array : Text.Mapped btcdAMD64SingleTypeBase btcdAMD64SingleType m)
    (byte : Text.Mapped btcdAMD64ByteTypeBase btcdAMD64ByteType m) :
    SingleInfo m btcdAMD64SingleTypeBase btcdAMD64ByteTypeBase := by
  have a := Text.readText (by decide +kernel) array
  have b := Text.readText (by decide +kernel) byte
  exact ⟨(a 0 8 (by decide +kernel)).trans (by decide +kernel),
    (a 8 8 (by decide +kernel)).trans (by decide +kernel),
    (a 21 1 (by decide +kernel)).trans (by decide +kernel),
    (a 23 1 (by decide +kernel)).trans (by decide +kernel),
    (a 48 8 (by decide +kernel)).trans (by decide +kernel),
    (a 64 8 (by decide +kernel)).trans (by decide +kernel),
    (b 0 8 (by decide +kernel)).trans (by decide +kernel),
    (b 8 8 (by decide +kernel)).trans (by decide +kernel),
    (b 21 1 (by decide +kernel)).trans (by decide +kernel),
    (b 23 1 (by decide +kernel)).trans (by decide +kernel)⟩

end BtcLean.Impl.ISA
