import BtcLean.Impl.Btcd.RiscV.Text

/-!
  # Relative jump tables in the linked interpreters

  Both interpreters load a four-byte displacement using a scaled
  opcode index. The table can be relocated along with the interpreter.

  Checked claims:
  * A mapped four-byte entry has the same value as the corresponding
    entry of the pinned image at address zero.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV

/-- An in-bounds table load from the mapped image equals the same
little-endian load from the pinned bytes at zero bias. -/
theorem dispatch_offset {table : Array (BitVec 8)} {base : Word} {m : Memory}
    {i : Nat} (mapped : Text.Mapped base table m) (fits : table.size ≤ 2 ^ 64)
    (inside : 4 * i + 4 ≤ table.size) :
    readLE m (base + BitVec.ofNat 64 (4 * i)) 4 =
      readLE (Text.text 0#64 table) (BitVec.ofNat 64 (4 * i)) 4 := by
  have byte (j : Nat) (hj : j < 4) :
      m (base + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) =
      Text.text 0#64 table (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j) := by
    have bound : 4 * i + j < table.size := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, mapped _ bound]
    have h : 4 * i + j < 2 ^ 64 := by omega
    rw [Text.text, BitVec.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    simp [bound]
  simp only [readLE]
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

end BtcLean.Impl.ISA
