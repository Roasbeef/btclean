import BtcLean.Impl.ISA.Direct
import BtcLean.Impl.ISA.Spend.DerFailure

/-!
  # The btcd DER indices and comparisons as machine words

  All bytes are unsigned. A body admitted by the two length tests
  fits both signed and unsigned comparisons, as do the two indices.

  Checked claims:
  * The caller's shortened length gives the correct total and bounds.
  * The two length octets account for precisely the entire prefix.
-/

namespace BtcLean.Impl.ISA.Spend.DerFailure

open BtcLean.Impl.Btcd.RiscV (Word)
open Tokenizer

variable {sig : List UInt8} {n : Nat}

/-- Every signature octet, including a length field, is below 256. -/
theorem small (sig : List UInt8) (i : Nat) : value sig i < 256 :=
  (sig.getD i 0).toNat_lt

/-- Both field lengths are unsigned bytes. -/
theorem lengths (sig : List UInt8) : lenR sig < 256 ∧ lenS sig < 256 :=
  ⟨small sig 3, small sig _⟩

/-- The shortened length minus two equals the DER total byte exactly
when that byte counts the entire body after the outer header. -/
theorem totalTest (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73) :
    (word (sig.length - 1) + -2 != word (value sig 1)) = true ↔
      value sig 1 ≠ sig.length - 3 := by
  have bound := small sig 1
  rw [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add,
    show (-2 : Word).toNat = 18446744073709551614 from rfl]
  simp only [word, BitVec.toNat_ofNat]
  omega

/-- The two signed bounds tests compare the actual offset of the S tag
or S length with the end of the shortened body. -/
theorem offsetTest (hi : sig.length ≤ 73) (d : Nat) (limit : d ≤ 7) :
    decide ((word (sig.length - 1)).toInt ≤ (word (lenR sig) + word d).toInt) = true ↔
      lenR sig + d ≥ sig.length - 1 := by
  have bound := (lengths sig).1
  rw [decide_eq_true_eq, ← BitVec.ofNat_add, word_signed (by omega), word_signed (by omega)]
  omega

/-- The combined length test counts both contents and six framing bytes. -/
theorem sumTest (lo : 9 ≤ sig.length) (hi : sig.length ≤ 73) :
    (word (sig.length - 1) != word (lenS sig) + (word (lenR sig) + 6)) = true ↔
      lenR sig + lenS sig + 7 ≠ sig.length := by
  obtain ⟨a, b⟩ := lengths sig
  rw [bne_iff_ne, ne_eq, ← BitVec.toNat_inj]
  simp only [word, BitVec.toNat_add, BitVec.toNat_ofNat, show (6 : Word).toNat = 6 from rfl]
  omega

/-- A represented field length tests zero precisely for the empty integer. -/
theorem emptyTest (bound : n < 256) : (word n == 0) = true ↔ n = 0 := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, show (0 : Word).toNat = 0 from rfl]
  omega

/-- The signed length test bypasses the padding check for a single byte. -/
theorem singleTest (bound : n < 256) :
    decide ((word n).toInt ≤ (1 : Word).toInt) = true ↔ n ≤ 1 := by
  rw [decide_eq_true_eq, word_signed (by omega), show (1 : Word).toInt = 1 from rfl]
  omega

/-- Every integer byte used on the admitted branch lies before the hash type. -/
theorem beforeEnd (hi : sig.length ≤ 73) (d : Nat) (fits : lenR sig + d < sig.length - 1) :
    (word (lenR sig) + word d).toNat < (word (sig.length - 1)).toNat := by
  rw [← BitVec.ofNat_add]
  simp only [word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.Spend.DerFailure
