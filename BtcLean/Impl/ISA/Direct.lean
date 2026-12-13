import BtcLean.Impl.ISA.OneByte
import Std.Tactic.BVDecide

/-!
  # Fixed-width Script data pushes

  Go uses signed int32 cursors, signed machine-word lengths and a
  masked offset when forming a slice. A live cursor lies below capacity.

  Checked claims:
  * The slice mask retains a live index below the signed capacity.
  * A direct push has total width one plus its opcode value.
  * Token.read succeeds exactly when that many bytes are available.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script

/-- The low word of a natural machine index. -/
abbrev word (n : Nat) : Word := BitVec.ofNat 64 n

/-- A represented nonnegative Go int has its natural value as a signed word. -/
theorem word_signed {n : Nat} (fit : n < 2 ^ 63) : (word n).toInt = (n : Int) := by
  rw [word, ← BitVec.ofInt_natCast]
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

/-- Subtracting an in-range cursor yields the remaining count. -/
theorem word_sub {n i : Nat} (h : i ≤ n) : word n - word i = word (n - i) := by
  rw [BitVec.sub_eq_iff_eq_add, word, word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

private theorem maskWord (x y : Word) (lt : x < y) (fit : y < 0x8000000000000000) :
    x &&& (x - y).sshiftRight 63 = x := by
  bv_decide

/-- The Go slice-base mask retains a live cursor below the represented capacity. -/
theorem slice_mask {pos cap : Nat} (lt : pos < cap) (fit : cap < 2 ^ 63) :
    word pos &&& (word pos - word cap).sshiftRight 63 = word pos := by
  apply maskWord
  · exact in_bounds lt (by omega)
  · change (BitVec.ofNat 64 cap).toNat < 2 ^ 63
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)]

/-- Direct data pushes occupy the opcode and the indicated number of bytes. -/
theorem direct_width {op : UInt8} (small : op.toNat ≤ 75) :
    OpcodeTable.width op = word (op.toNat + 1) := by
  simp only [OpcodeTable.width, Token.directPushLength, ite_eq_left small, word]

/-- The linked signed width is strictly larger than one for a nonempty direct push. -/
theorem direct_positive {op : UInt8} (lo : 1 ≤ op.toNat) (small : op.toNat ≤ 75) :
    1 < (OpcodeTable.width op).toInt := by
  rw [direct_width small, word_signed (by omega)]
  omega

/-- For all direct pushes the Lean parser succeeds exactly when the payload
fits, including the case where it ends at the last script byte. -/
theorem read_direct {op : UInt8} (small : op.toNat ≤ 75) (tail : List UInt8) :
    Token.read op tail = if op.toNat ≤ tail.length then
      some (⟨op, tail.take op.toNat⟩, tail.drop op.toNat) else none := by
  have zero : Token.lengthFieldSize op = 0 := by
    have ne (x : UInt8) (h : 75 < x.toNat) : op ≠ x := by
      intro eq
      rw [eq] at small
      omega
    simp [Token.lengthFieldSize, ne 0x4c (by decide), ne 0x4d (by decide), ne 0x4e (by decide)]
  have field : Serialize.decodeBitVecLE (Token.lengthFieldSize op) tail = some (0, tail) := by
    rw [zero]
    rfl
  simp [Token.read, field, Token.directPushLength, small, List.length_take]

end BtcLean.Impl.ISA.Tokenizer
