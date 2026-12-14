import BtcLean.Impl.ISA.Spend.KeyHash
import BtcLean.Impl.ISA.TokenSlice

/-!
  # The first unlocking push's slice capacity

  Checked claims:
  * In a complete two-push script, the tokenizer's first slice has
    room for the entire signature and hence for its shortened prefix.
-/

namespace BtcLean.Impl.ISA.Spend

open BtcLean.Script BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.Tokenizer

variable {sig : List UInt8} {signature key : Token}

/-- The first push has room for all signature bytes after its opcode
and optional length field. -/
theorem PushSequence.signatureSpace (unlock : PushSequence sig [signature, key]) :
    (word signature.data.length).toNat ≤ (sliceCapacity 0 sig.length signature.opcode).toNat := by
  have wider : OpcodeTable.width signature.opcode ≠ 1 := by
    intro one
    cases sig with
    | nil => exact List.cons_ne_nil _ _ (unlock.nil_iff.mp rfl)
    | cons op tail =>
      obtain ⟨head, rest, more, eq, read, pos, _⟩ := unlock.read
      obtain ⟨rfl, _⟩ := List.cons.inj eq
      rw [(Token.read_consumes read).1] at one
      rw [OpcodeTable.read_of_width_one op tail one] at read
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
      exact Nat.lt_irrefl 0 pos
  have short := unlock.pairLength
  have bound := unlock.parses
  rw [Parses, unlock.readAll] at bound
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Token.byteSize] at bound
  rw [sliceCapacity, ite_eq_right wider, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Removing the final hash-type byte stays within the same backing
capacity, including when it leaves an empty prefix. -/
theorem PushSequence.signaturePrefix (unlock : PushSequence sig [signature, key]) :
    (word signature.data.dropLast.length).toNat ≤
      (sliceCapacity 0 sig.length signature.opcode).toNat := by
  apply Nat.le_trans _ unlock.signatureSpace
  have limit := (unlock.bounds signature (by simp)).2
  simp only [List.length_dropLast, word, BitVec.toNat_ofNat]
  omega

end BtcLean.Impl.ISA.Spend
