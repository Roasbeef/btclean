import BtcLean.Impl.ISA.GoBuffer

/-!
  # A new Go buffer

  The allocator returns a zero object, and a zero buffer is empty.

  Checked claims:
  * A new object of 40 zero bytes is a buffer without a slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {o : Word} {I : Word → Prop}
  {first m : Memory}

/-- A new object of 40 zero bytes is an empty buffer. -/
theorem GoBuffer.empty (own : GoLocals.Fresh p H a I first m [(o, 40)])
    (align : o.toNat % 8 = 0) (zero : ∀ i, i < 40 → m (o + word i) = 0) :
    GoBuffer p H a I first o 0 0 [] m := by
  obtain ⟨own, free⟩ := own _ (List.mem_singleton_self _)
  have clear (off : Nat) (fits : off + 8 ≤ 40) : readLE m (o + word off) 8 = 0 := by
    have byte (j : Nat) (hj : j < 8) : m (o + word off + BitVec.ofNat 64 j) = 0 := by
      rw [BitVec.add_assoc, show word off + BitVec.ofNat 64 j = word (off + j) from
        (BitVec.ofNat_add off j).symm]
      exact zero _ (by omega)
    simp only [readLE, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide),
      byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide),
      byte 7 (by decide)]
    decide
  have none {P : Word → Prop} : Span P 0 (0 : Word).toNat :=
    ⟨by decide, fun _ no => absurd no (Nat.not_lt_zero _)⟩
  exact {
    head := own
    data := ⟨none, none, none, none, fun _ _ => Nat.zero_le _⟩
    aligned := align
    apart := fun _ no => absurd no (Nat.not_lt_zero _)
    newHead := free
    newData := fun _ no => absurd no (Nat.not_lt_zero _)
    holds := ⟨(congrArg (readLE m · 8) (BitVec.add_zero o)).symm.trans (clear 0 (by decide)),
      clear 8 (by decide), clear 16 (by decide), clear 24 (by decide), Nat.zero_le _, by decide,
      rfl⟩ }

end BtcLean.Impl.ISA
