import BtcLean.Impl.ISA.TokenSlice

/-!
  # The capacity of a token's slice

  Checked claims:
  * The payload of a data push fits the capacity of its slice.
  * The capacity is a valid Go slice capacity.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Script (Token)
open BtcLean.Impl.Btcd.RiscV

/-- The payload fits, and the capacity is a valid Go slice capacity. An empty
push has the nil slice. -/
theorem slice_room {token : Token} {pos cap : Nat}
    (kind : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (fits : pos + token.byteSize ≤ cap) (limit : cap < 2 ^ 63) :
    token.data.length ≤ (sliceCapacity pos cap token.opcode).toNat ∧
      (sliceCapacity pos cap token.opcode).toNat < 2 ^ 63 := by
  rcases kind with ⟨lo, hi⟩ | rfl
  · have wider : OpcodeTable.width token.opcode ≠ 1 := by
      have all : ∀ i : Fin 79, 1 ≤ i.val → OpcodeTable.width (UInt8.ofNat i.val) ≠ 1 := by
        decide +kernel
      simpa using all ⟨token.opcode.toNat, by omega⟩ lo
    unfold Token.byteSize at fits
    rw [sliceCapacity, ite_eq_right wider, word, BitVec.toNat_ofNat]
    omega
  · exact ⟨Nat.zero_le _, by rw [sliceCapacity, ite_eq_left (by decide)]; decide⟩

end BtcLean.Impl.ISA.Tokenizer
