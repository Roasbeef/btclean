import BtcLean.Impl.ISA.RV64.EvalCharge
import BtcLean.Script.Interpreter.Opcode

/-!
  # Core's RV64 disabled-opcode mask

  The interpreter checks the unsigned distance from OP_CAT and
  shifts a mask only inside that range. A zero bit marks a disabled
  opcode.

  Checked claims:
  * The range test and the linked mask select exactly the disabled
    bytes in the independent interpreter.
  * The linked test takes every disabled byte to the status 16 branch
    before checking whether the current conditional is active.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script

set_option maxRecDepth 65536

/-- The word constructed by the linked loop prelude at offsets 354 and 358. -/
def enabledMask : Word := 0xfffffffff07e7e10

/-- The instruction at offset 432 computes a signed word difference from OP_CAT. -/
def maskIndex (n : Nat) : Word := ((word n + -126).truncate 32).signExtend 64

/-- Exactly the fifteen disabled bytes pass the range test and select a zero bit. -/
theorem disabled_iff (op : UInt8) :
    (Opcode.ofByte op).isDisabled = true ↔
      (maskIndex op.toNat).toNat ≤ 27 ∧
        enabledMask.sshiftRight ((maskIndex op.toNat &&& 63).toNat) &&& 1 = 0 := by
  rw [Opcode.ofByte_isDisabled]
  have all : ∀ n < 256, n ∈ Opcode.disabledBytes ↔
      (maskIndex n).toNat ≤ 27 ∧
        enabledMask.sshiftRight ((maskIndex n &&& 63).toNat) &&& 1 = 0 := by
    decide +kernel
  exact all op.toNat op.toNat_lt

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word} {op : UInt8}

/-- After a successful operation count check the disabled-opcode mask
sends every disabled byte to offset 858, even inside an inactive branch. -/
theorem disabledBranch (mapped : Text.Mapped base body m) (ex : TextAccess p base body.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (arg : r 11 = word op.toNat) (mask : readLE m (r 2 + 64) 8 = enabledMask)
    (bad : (Opcode.ofByte op).isDisabled = true) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 858 ∧ t.mem = m ∧
      ∀ j, j ≠ 14 → j ≠ 15 → t.regs j = r j) := by
  obtain ⟨small, zero⟩ := (disabled_iff op).mp bad
  rv_block mapped
  rw [arg, ite_eq_right (by rw [decide_eq_true_eq]; exact Nat.not_lt_of_ge small)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [mask, ite_eq_left (by rw [beq_iff_eq]; exact zero)]
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

end BtcLean.Impl.ISA.RV64.Eval
