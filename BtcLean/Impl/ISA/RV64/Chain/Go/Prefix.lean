import BtcLean.Impl.ISA.RV64.Chain.Go.Given

/-!
  # The first bytes of a range

  A slice of Go has a length and a larger capacity. Copies use only the first
  part of its storage, and they do not need its alignment.

  Checked claims:
  * `shown_prefix` and `owned_prefix`: the first bytes of a range keep its
    permissions.
  * `count_shift`: the size of `n` words in bytes.
  * `count_pred`: one less than a count.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic

variable {read write : Word → Prop} {al i n k : Nat} {a : Word}

private theorem span_prefix {able : Word → Prop} (h : Span able a n) (le : k ≤ n) :
    Span able a k :=
  ⟨(Nat.add_le_add_left le _).trans h.1, fun j lt => h.2 j (lt_of_lt_of_le lt le)⟩

/-- The first bytes can be read. -/
theorem shown_prefix (h : Shown read al (a, n)) (le : k ≤ n) (dvd : al % i = 0) :
    Shown read i (a, k) :=
  ⟨Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero dvd).trans (Nat.dvd_of_mod_eq_zero h.1)),
    span_prefix h.2 le⟩

/-- They can be written. -/
theorem owned_prefix (h : Owned read write al (a, n)) (le : k ≤ n) (dvd : al % i = 0) :
    Owned read write i (a, k) :=
  ⟨shown_prefix h.1 le dvd, span_prefix h.2 le⟩

/-- The size of `n` words. -/
theorem count_shift (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- One less than a count. -/
theorem count_pred (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show 1#64 + 18446744073709551615#64 = 0#64 from rfl,
    BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.Go
