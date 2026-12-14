import BtcLean.Impl.ISA.RV64.EvalCharge

/-!
  # The RV64 OP_CODESEPARATOR policy test

  In base Script the interpreter examines the saved flag word at
  SP + 56. With the constant-script-code policy off, an active
  OP_CODESEPARATOR skips the table and enters the handler directly.

  Checked claims:
  * After charging the opcode, the linked flag and active-branch
    tests reach the direct handler without a memory write.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word}

/-- With bit 16 of the flags clear the active base OP_CODESEPARATOR
enters the handler at offset 5192 with both copies of the alternate stack bounds. -/
theorem separator (mapped : Text.Mapped base body m) (ex : TextAccess p base body.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (arg : r 11 = 171) (active : r 24 = -1)
    (policy : readLE m (r 2 + 56) 8 &&& 0x10000 = 0) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 5192 ∧ t.mem = m ∧
      t.regs 14 = readLE m (r 2 + 336) 8 ∧ t.regs 13 = readLE m (r 2 + 344) 8 ∧
      t.regs 26 = readLE m (r 2 + 336) 8 ∧ t.regs 25 = readLE m (r 2 + 344) 8 ∧
      ∀ j, j ∉ [13, 14, 15, 25, 26] → t.regs j = r j) := by
  rv_block mapped
  rw [arg, ite_eq_left (by decide)]
  rv_block mapped
  rw [arg, ite_eq_left (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases baseMode : r 21 = 0
  case' pos =>
    rw [baseMode, ite_eq_right (by decide)]
    rv_block mapped
    refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
    have off (x : Word) (h : x &&& 0x10000 = 0) : x >>> 16 &&& 1 = 0 := by bv_decide
    rw [off _ policy, ite_eq_left (by decide)]
  case' neg => rw [ite_eq_left (by simpa using baseMode)]
  all_goals
    rv_block mapped
    rw [active, ite_eq_right (by decide)]
    rv_block mapped
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j13, j14, j15, j25, j26⟩ := hj
    simp [put_apply, j13, j14, j15, j25, j26]

end BtcLean.Impl.ISA.RV64.Eval
