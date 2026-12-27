import BtcLean.Impl.ISA.RV64.Call
import BtcLean.Impl.ISA.Reflect.Shape

/-!
  # The permissions of the memory ranges of a run

  Checked claims:
  * An aligned part of a range is an aligned access.
-/

namespace BtcLean.Impl.ISA.Reflect.Shape

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions Span DataAccess)

/-- The range has the described place and permissions. -/
structure Fits (A : Assignment) (p : Permissions) (s : Shape) : Prop where
  /-- Every byte is readable and no address wraps. -/
  readable : Span p.readable (s.start A) s.size
  /-- Every byte of a writable range accepts stores. -/
  writable : s.writable = true → Span p.writable (s.start A) s.size
  /-- The first byte has the known alignment. -/
  aligned : (s.start A).toNat % s.align = 0

variable {A : Assignment} {s : Shape} {rel width : Nat}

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

end BtcLean.Impl.ISA.Reflect.Shape
