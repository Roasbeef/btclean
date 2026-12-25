import BtcLean.Impl.ISA.X86.WireTx

/-!
  # The record loops of the transaction serializer on x86-64

  btcEncode walks over the inputs and then over the outputs. Both loops test
  the position in the same registers.

  Checked claims:
  * The exit test compares the position with the number of entries.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word word_signed)

/-- The registers at the test of a loop over `n` table entries from `table`,
at position `j`. -/
structure Loop (tx table : Word) (n j : Nat) (s : State) : Prop where
  /-- The transaction. -/
  body : s.regs 2 = tx
  /-- The address of the table. -/
  entry : s.regs 11 = table
  /-- The number of entries. -/
  count : s.regs 12 = word n
  /-- The position. -/
  index : s.regs 0 = word j

/-- The loop goes on before the last entry. -/
theorem more {n j : Nat} (lt : j < n) (small : n < 2 ^ 32) :
    ¬ decide ((word n).toInt ≤ (word j).toInt) = true := by
  rw [word_signed (by omega), word_signed (by omega), decide_eq_true_eq]
  omega

/-- The loop ends after the last entry. -/
theorem done (n : Nat) : decide ((word n).toInt ≤ (word n).toInt) = true :=
  decide_eq_true le_rfl

/-- The next position. -/
theorem next_index (j : Nat) : word j + 1 = word (j + 1) := (BitVec.ofNat_add (n := 64) j 1).symm

/-- The offset of an entry in its table. -/
theorem entry_offset (j : Nat) : word j <<< 3 = word (8 * j) := by
  rw [word, word, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 j = x
  bv_decide

end BtcLean.Impl.ISA.X86.Wire
