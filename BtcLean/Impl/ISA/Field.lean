import BtcLean.Impl.ISA.Prefix

/-!
  # Slicing after the PUSHDATA header

  Both targets subtract the opcode and length field from the script
  length and capacity before reading the body.

  Checked claims:
  * A complete header fits in both length and capacity.
  * The machine subtraction gives the remaining length in bytes.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV

/-- Go advances from the length field to the body only if the new slice
has nonzero capacity. -/
def payloadBase (data : Word) (pos k cap : Nat) : Word :=
  data + word (pos + 1) + (if cap - (pos + 1 + k) = 0 then 0 else word k)

/-- Subtracting the field and the opcode leaves the remaining bytes. -/
theorem after_header {pos size k : Nat} (lt : pos < size) (fit : k ≤ size - (pos + 1)) :
    word (size - pos) - word k + (-1) = word (size - (pos + 1 + k)) := by
  rw [word_sub (by omega : k ≤ size - pos), BitVec.add_neg_eq_sub]
  have delta : size - (pos + 1 + k) = size - pos - k - 1 := by omega
  rw [delta]
  exact word_sub (by omega : 1 ≤ size - pos - k)

/-- A complete length field inside a represented slice also fits its capacity. -/
theorem field_bounds {k pos size cap : Nat} (fits : size ≤ cap) (bound : cap < 2 ^ 63)
    (full : k ≤ size - (pos + 1)) :
    k ≤ (word (size - (pos + 1))).toNat ∧ k ≤ (word (cap - (pos + 1))).toNat ∧
      (word k).toNat ≤ (word (size - (pos + 1))).toNat := by
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : size - (pos + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : cap - (pos + 1) < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  omega

end BtcLean.Impl.ISA.Tokenizer
