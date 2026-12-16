import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedHash

/-!
  # Counting Core transaction records on RV64

  The hash routine subtracts each pair of vector pointers, shifts by
  three, then multiplies by a modular inverse. Both endpoints come
  from the selected transaction. The input stride is 104 bytes and
  the output stride is 40 bytes.

  Checked claims:
  * Each shifted product is the exact vector length.
  * The loaded pointers give those lengths throughout the layout bounds.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.Legacy (transaction HeaderAt)
open Tokenizer (word)

variable {m : Memory} {body : TxBody}

private theorem vectorCount (a inv : Word) (width n : Nat)
    (inverse : word width * inv = 1#64) (fits : 8 * (n * width) < 2 ^ 63) :
    (a + word (8 * (n * width)) - a).sshiftRight 3 * inv = word n := by
  have clear : (word (8 * (n * width))).msb = false := by
    rw [word, BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have shifted : (word (8 * (n * width))).sshiftRight 3 = word (n * width) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sshiftRight_of_msb_false clear, word, word, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.add_comm, BitVec.add_sub_cancel, shifted,
    show word (n * width) = word n * word width from BitVec.ofNat_mul n width,
    BitVec.mul_assoc, inverse, BitVec.mul_one]

/-- The linked input stride and inverse recover the number of inputs
from the original transaction vector without signed overflow. -/
theorem hashInputCount (h : HeaderAt m body) (limits : Spend.TxLimits body) :
    (readLE m (transaction + 8) 8 - readLE m transaction 8).sshiftRight 3 *
      0x4ec4ec4ec4ec4ec5 = word body.inputs.val.length := by
  rw [h.inputStart, h.inputEnd, Core.Legacy.entry,
    show 104 * body.inputs.val.length = 8 * (body.inputs.val.length * 13) by omega]
  exact vectorCount _ _ _ _ (by decide) (by have := limits.inputs; omega)

/-- The linked output stride and inverse recover the output count,
including the empty vector used in the missing-output SINGLE case. -/
theorem hashOutputCount (h : HeaderAt m body) (limits : Spend.TxLimits body) :
    (readLE m (transaction + 32) 8 - readLE m (transaction + 24) 8).sshiftRight 3 *
      0xcccccccccccccccd = word body.outputs.val.length := by
  rw [h.outputStart, h.outputEnd, Core.Legacy.entry,
    show 40 * body.outputs.val.length = 8 * (body.outputs.val.length * 5) by omega]
  exact vectorCount _ _ _ _ (by decide) (by have := limits.outputs; omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
