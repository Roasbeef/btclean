import BtcLean.Script.SigOps.Count

/-!
  # How a compiler tests an opcode for a signature check

  A range test is a subtraction in eight bits and one comparison.

  Checked claims:
  * `code_byte`: a register with an opcode has no upper bits.
  * `low_byte`: a byte in memory has the lower bits of the register.
  * `single_test`, `multi_test`: the two pairs of opcodes that the consensus rules count.
  * `keys_test`, `keys_value`: the opcodes for the numbers from 1 to 16.
  * `adds_one`, `adds_none`, `adds_most`, `adds_keys`: what one opcode adds to the count.
-/

namespace BtcLean.Impl.ISA.BlockRules

open BtcLean.Script

private theorem each {P : UInt8 → Prop}
    (check : ∀ h l : Fin 16, P (UInt8.ofNat (16 * h.val + l.val))) (op : UInt8) : P op := by
  have bound := op.toNat_lt
  have := check ⟨op.toNat / 16, by omega⟩ ⟨op.toNat % 16, by omega⟩
  rwa [Nat.div_add_mod, UInt8.ofNat_toNat] at this

/-- An opcode is one byte. -/
theorem code_byte : ∀ op : UInt8, BitVec.ofNat 64 op.toNat &&& 255#64 = BitVec.ofNat 64 op.toNat :=
  each (by decide +kernel)

/-- A register whose lower byte is stored and loaded. -/
theorem low_byte (x : BitVec 64) : (x.setWidth 8).setWidth 64 = x &&& 255#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The test for a check of one signature. -/
theorem single_test : ∀ op : UInt8,
    1 < (BitVec.ofNat 64 op.toNat + 84#64 &&& 255#64).toNat ↔
      isCheckSigOpcode op = false := each (by decide +kernel)

/-- The test for a check of several signatures. -/
theorem multi_test : ∀ op : UInt8,
    1 < (BitVec.ofNat 64 op.toNat + 82#64 &&& 255#64).toNat ↔
      isCheckMultiSigOpcode op = false := each (by decide +kernel)

/-- The test for a number of keys. -/
theorem keys_test : ∀ op : UInt8,
    15 < (BitVec.ofNat 64 op.toNat + 18446744073709551535#64 &&& 255#64).toNat ↔
      ¬(0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60) := each (by decide +kernel)

/-- The number of keys. -/
theorem keys_value : ∀ op : UInt8, 0x51 ≤ op.toNat ∧ op.toNat ≤ 0x60 →
    BitVec.ofNat 64 op.toNat + 18446744073709551536#64 &&& 255#64 =
      BitVec.ofNat 64 (op.toNat - 0x50) := each (by decide +kernel)

variable {accurate : Bool} {previous op : UInt8}

/-- A check of one signature counts once. -/
theorem adds_one (single : isCheckSigOpcode op = true) :
    opcodeSigOps accurate previous op = 1 := by
  rw [opcodeSigOps, ite_eq_left single]

/-- Other opcodes do not count. -/
theorem adds_none (single : isCheckSigOpcode op = false)
    (multi : isCheckMultiSigOpcode op = false) : opcodeSigOps accurate previous op = 0 := by
  simp [opcodeSigOps, single, multi]

/-- Without a number of keys, a check of several signatures counts 20 times. -/
theorem adds_most (single : isCheckSigOpcode op = false) (multi : isCheckMultiSigOpcode op = true)
    (open_ : accurate = false ∨ ¬(0x51 ≤ previous.toNat ∧ previous.toNat ≤ 0x60)) :
    opcodeSigOps accurate previous op = 20 := by
  rw [opcodeSigOps, single, multi, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right]
  · rfl
  · rintro ⟨rfl, keys⟩
    exact open_.elim (by decide) (absurd keys)

/-- With a number of keys, it counts that number. -/
theorem adds_keys (single : isCheckSigOpcode op = false) (multi : isCheckMultiSigOpcode op = true)
    (keys : 0x51 ≤ previous.toNat ∧ previous.toNat ≤ 0x60) :
    opcodeSigOps true previous op = previous.toNat - 0x50 := by
  rw [opcodeSigOps, single, multi, ite_eq_right (by decide), ite_eq_left rfl,
    ite_eq_left ⟨rfl, keys⟩]

end BtcLean.Impl.ISA.BlockRules
