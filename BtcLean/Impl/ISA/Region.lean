import BtcLean.Impl.ISA.RV64.Access
import BtcLean.Impl.Btcd.RiscV.Heap

/-!
  # Executable ranges within large linked symbols

  The kernel can check a short range of an interpreter without
  reducing the complete instruction array on each lookup. The
  original symbol mapping and permissions supply the range.

  Checked claims:
  * All bytes of the selected range remain mapped at the correct PC.
  * A range within the original image inherits access and frame separation.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)

/-- The bytes at a given offset, truncated at the end of the symbol. -/
def region (code : Array (BitVec 8)) (off len : Nat) : Array (BitVec 8) :=
  ((code.toList.drop off).take len).toArray

variable {code : Array (BitVec 8)} {off len size : Nat} {base sp : Word}
  {m : Memory} {permit : Word → Prop}

/-- An in-bounds region has its requested length. -/
theorem region_size (fits : off + len ≤ code.size) : (region code off len).size = len := by
  simp only [region, List.size_toArray, List.length_take, List.length_drop, Array.length_toList]
  omega

/-- Every instruction byte in the selected range is a byte of the
original image at its original address. -/
theorem region_mapped (mapped : Text.Mapped base code m) (off len : Nat) :
    Text.Mapped (base + BitVec.ofNat 64 off) (region code off len) m := by
  intro i hi
  have inside : off + i < code.size := by
    simp only [region, List.size_toArray, List.length_take, List.length_drop,
      Array.length_toList] at hi
    omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, mapped _ inside,
    getElem!_pos code (off + i) inside, getElem!_pos (region code off len) i hi]
  simp [region]

/-- Executable bytes cover each in-bounds instruction range. -/
theorem region_span (access : Span permit base code.size) (fits : off + len ≤ code.size) :
    Span permit (base + BitVec.ofNat 64 off) (region code off len).size :=
  (region_size fits).symm ▸ access.field off len fits

/-- A disjoint frame is also disjoint from the selected instruction range. -/
theorem region_apart (safe : DisjointRead sp size base code.size) (fits : off + len ≤ code.size) :
    DisjointRead sp size (base + BitVec.ofNat 64 off) (region code off len).size :=
  (region_size fits).symm ▸ safe.field off len fits

end BtcLean.Impl.ISA
