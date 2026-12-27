import BtcLean.Impl.Btcd.RiscV.Heap
import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.Symbolic.Assignment
import Std.Tactic.BVDecide

/-!
  # The memory ranges of a symbolic run

  A run touches a few ranges: its stack frame, the objects of the caller and
  constant tables. A range starts at a known offset from a base address. The
  view of a range is a small memory of its own, which is zero outside.

  Checked claims:
  * A read inside a range is a read of its view.
  * A store inside a range is a store to its view.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)

/-- The place of one range and the kind of access to it. -/
structure Shape where
  /-- The number of the base address. -/
  base : Nat
  /-- The offset of the first byte from the base. -/
  offset : Nat
  /-- The number of bytes. -/
  size : Nat
  /-- The known alignment of the first byte. -/
  align : Nat
  /-- The run may store to the range. -/
  writable : Bool
  deriving Repr, Inhabited, Lean.ToExpr

namespace Shape

/-- The address of the first byte. -/
def start (A : Assignment) (s : Shape) : Word := A.base s.base + BitVec.ofNat 64 s.offset

/-- The bytes of the range by offset. -/
def view (A : Assignment) (s : Shape) (m : Memory) : Memory := fun x =>
  if x.toNat < s.size then m (s.start A + x) else 0

/-- The range has the described place and permissions. -/
structure Fits (A : Assignment) (p : Permissions) (s : Shape) : Prop where
  /-- Every byte is readable and no address wraps. -/
  readable : Span p.readable (s.start A) s.size
  /-- Every byte of a writable range accepts stores. -/
  writable : s.writable = true → Span p.writable (s.start A) s.size
  /-- The first byte has the known alignment. -/
  aligned : (s.start A).toNat % s.align = 0

variable {A : Assignment} {p : Permissions} {s : Shape} {m : Memory} {rel width : Nat}

/-- An aligned part of a range is an aligned access. -/
theorem Fits.access {permit : Word → Prop} (span : Span permit (s.start A) s.size)
    (aligned : (s.start A).toNat % s.align = 0) (bound : rel + width ≤ s.size)
    (whole : s.align % width = 0) (part : rel % width = 0) :
    DataAccess permit (s.start A + BitVec.ofNat 64 rel) width := by
  refine ⟨?_, span.field rel width bound⟩
  have fits := span.1
  rcases Nat.eq_zero_or_pos width with rfl | pos
  · obtain rfl : rel = 0 := by simpa using part
    rw [Nat.mod_zero] at whole
    rw [whole, Nat.mod_zero] at aligned
    simp [aligned]
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := rel) (by omega)]
    have dvd : width ∣ (s.start A).toNat + rel :=
      Nat.dvd_add ((Nat.dvd_of_mod_eq_zero whole).trans (Nat.dvd_of_mod_eq_zero aligned))
        (Nat.dvd_of_mod_eq_zero part)
    rcases Nat.lt_or_ge ((s.start A).toNat + rel) (2 ^ 64) with lt | ge
    · rw [Nat.mod_eq_of_lt lt]
      exact Nat.mod_eq_zero_of_dvd dvd
    · omega

/-- A read inside the range is a read of its view. -/
theorem read_view (bound : rel + width ≤ s.size) :
    readLE (s.view A m) (BitVec.ofNat 64 rel) width =
      readLE m (s.start A + BitVec.ofNat 64 rel) width := by
  induction width with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (by omega), view, BitVec.add_assoc, ← BitVec.ofNat_add]
    have : (BitVec.ofNat 64 (rel + n)).toNat < s.size := by
      rw [BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    rw [ite_eq_left this]

/-- A store inside the range is a store to its view. -/
theorem store_view (v : Word) (bound : rel + width ≤ s.size) (fits : s.size ≤ 2 ^ 64)
    (pos : 0 < width) : s.view A (storeLE width m (s.start A + BitVec.ofNat 64 rel) v) =
      storeLE width (s.view A m) (BitVec.ofNat 64 rel) v := by
  have small : rel < 2 ^ 64 := by omega
  funext x
  have eq : s.start A + x - (s.start A + BitVec.ofNat 64 rel) = x - BitVec.ofNat 64 rel := by
    generalize s.start A = a
    generalize BitVec.ofNat 64 rel = r
    bv_decide
  unfold view storeLE
  rw [eq]
  dsimp only
  by_cases inside : (x - BitVec.ofNat 64 rel).toNat < width
  · have : x.toNat < s.size := by
      have move := BitVec.toNat_sub x (BitVec.ofNat 64 rel)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at move
      have := x.isLt
      omega
    simp only [inside, this, ↓reduceIte]
  · simp only [inside, ↓reduceIte]

/-- A store to a disjoint range keeps the view. -/
theorem store_other {u : Shape} (v : Word) (bound : rel + width ≤ u.size)
    (apart : DisjointRead (u.start A) u.size (s.start A) s.size) :
    s.view A (storeLE width m (u.start A + BitVec.ofNat 64 rel) v) = s.view A m := by
  funext x
  unfold view
  split
  · rename_i lt
    have gap := (apart.storeField rel width bound) x.toNat lt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
    exact ite_eq_right (Nat.not_lt.mpr gap)
  · rfl

end Shape

end BtcLean.Impl.ISA.Symbolic
