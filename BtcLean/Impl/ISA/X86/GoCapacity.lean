import BtcLean.Impl.ISA.X86.GoEnter

/-!
  # The capacity of a Go slice on x86-64

  The hash functions of btcd compare capacities as signed numbers. So their callers have to show
  that a capacity is small.

  Checked claims:
  * All addresses with a permission are user addresses, so a readable slice is small.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

variable {p : Permissions} {a cap : Word} {k n : Nat}

/-- A readable slice is short. -/
theorem Canonical.short (user : Canonical p) (span : Span p.readable a n) : n ≤ 2 ^ 47 := by
  by_contra! long
  have first := user _ (.inl (span.2 0 (by omega)))
  have last := user _ (.inl (span.2 (2 ^ 47) long))
  have fits := span.1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at first last
  omega

/-- The capacity of a readable slice is legal. -/
theorem Canonical.legal (user : Canonical p) (span : Span p.readable a cap.toNat)
    (fits : k ≤ cap.toNat) : k ≤ cap.toNat ∧ cap.toNat < 2 ^ 63 :=
  ⟨fits, Nat.lt_of_le_of_lt (user.short span) (by decide)⟩

end BtcLean.Impl.ISA.X86
