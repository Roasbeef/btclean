import BtcLean.Impl.ISA.StackPush

/-!
  # The x86-64 stack slice address

  Both the data-push handler and nipN use the depth after the
  push to compute the last item's address.

  Checked claims:
  * The linked scaled index and a displacement address the same
    byte as the corresponding offset within the last slice.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Tokenizer (word)

private theorem shifted (d : Nat) :
    (word (d + 1) + (word (d + 1) <<< 1)) <<< 3 = word (24 * d) + 24 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change (word (d + 1) + word (d + 1) * 2) * 8 = word (24 * d) + 24
  have scale (x : Word) : x + x * 2 = x * 3 := by
    rw [show (3 : Word) = 1 + 2 from rfl, BitVec.mul_add, show x * 1 = x from BitVec.mul_one x]
  rw [scale, BitVec.mul_assoc, word, word, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_mul,
    BitVec.mul_comm (BitVec.ofNat 64 d)]
  rfl

/-- The scaled depth addresses the end of the last slice. The same
signed displacement therefore indexes that item from its end. -/
theorem stackSlotAddress (main delta : Word) (d : Nat) :
    main + (((word (d + 1) + ((word (d + 1) <<< 1) + 0)) <<< 3) + delta) =
      StackPush.slot main d + (24 + delta) := by
  have addZero (x : Word) : x + 0 = x := BitVec.add_zero x
  simp only [addZero, shifted, StackPush.slot, BitVec.add_assoc]


end BtcLean.Impl.ISA.X86.Execute
