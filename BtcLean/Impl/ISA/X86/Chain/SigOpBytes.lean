import BtcLean.Impl.ISA.BlockRules.SigOpTests

/-!
  # How btcd tests an opcode for a signature check on x86-64

  A range test is a subtraction in 32 bits and one comparison of the lower byte.

  Checked claims:
  * `single_byte`, `multi_byte`: the two pairs of opcodes that the consensus rules count.
  * `keys_byte`, `keys_sum`: the opcodes for the numbers from 1 to 16.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Script

private theorem each {P : UInt8 → Prop}
    (check : ∀ h l : Fin 16, P (UInt8.ofNat (16 * h.val + l.val))) (op : UInt8) : P op := by
  have bound := op.toNat_lt
  have := check ⟨op.toNat / 16, by omega⟩ ⟨op.toNat % 16, by omega⟩
  rwa [Nat.div_add_mod, UInt8.ofNat_toNat] at this

/-- The test for a check of one signature. -/
theorem single_byte : ∀ op : UInt8,
    1 < (((BitVec.ofNat 64 op.toNat + 84#64).setWidth 32 |>.setWidth 64).setWidth 8).toNat ↔
      isCheckSigOpcode op = false := each (by decide +kernel)

/-- The test for a check of several signatures. -/
theorem multi_byte : ∀ op : UInt8,
    1 < (((BitVec.ofNat 64 op.toNat + 82#64).setWidth 32 |>.setWidth 64).setWidth 8).toNat ↔
      isCheckMultiSigOpcode op = false := each (by decide +kernel)

/-- The test for a number of keys. -/
theorem keys_byte : ∀ op : UInt8,
    15 < (((BitVec.ofNat 64 op.toNat + 18446744073709551535#64).setWidth 32 |>.setWidth
      64).setWidth 8).toNat ↔ ¬(0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60) := each (by decide +kernel)

/-- The number of keys. -/
theorem keys_sum : ∀ op : UInt8, 0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60 →
    (((BitVec.ofNat 64 op.toNat).setWidth 32 + 4294967216#32).setWidth 64 |>.setWidth 8).setWidth
      64 = BitVec.ofNat 64 (op.toNat - 0x50) := each (by decide +kernel)

end BtcLean.Impl.ISA.X86.Chain
