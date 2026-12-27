import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # Parts of byte strings in memory

  Checked claims:

  * `bytes_take`, `bytes_drop`: the first and the last bytes of a string.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)

variable {m : Memory} {a : Word} {xs : List UInt8}

/-- The first bytes of a string. -/
theorem bytes_take (h : Symbolic.Bytes m a xs) (n : Nat) : Symbolic.Bytes m a (xs.take n) := by
  intro i lt
  rw [List.length_take] at lt
  rw [List.getElem_take]
  exact h i (by omega)

/-- The bytes behind them. -/
theorem bytes_drop (h : Symbolic.Bytes m a xs) (n : Nat) :
    Symbolic.Bytes m (a + BitVec.ofNat 64 n) (xs.drop n) := by
  intro i lt
  rw [List.length_drop] at lt
  rw [List.getElem_drop, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (n + i) (by omega)

end BtcLean.Impl.ISA.RV64.Decode
