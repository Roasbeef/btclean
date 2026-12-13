import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.EvalDispatch

/-!
  # Routing a counted RV64 OP_NOP to the jump table

  After the count check the linked base interpreter tests the
  disabled range and OP_CODESEPARATOR before a distant branch
  checks whether the current conditional is active.

  Checked claims:
  * An active OP_NOP reaches the base-version jump table with
    the opcode in both a1 and a2.
  * The branch changes only scratch registers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {base : Word}

private def routeWindow := isa_region coreRV64EvalScript 15438 14

/-- The out-of-line active branch check in EvalScript. -/
def activeCode := routeWindow.val

/-- The active branch check comes from the linked EvalScript image. -/
theorem activeCode_eq : activeCode = region coreRV64EvalScript 15438 14 := routeWindow.property

private theorem rangeTest (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size) (op : r 11 = 97) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 15438 ∧ t.mem = m ∧
      ∀ j, j ≠ 14 → j ≠ 15 → t.regs j = r j) := by
  rv_block mapped
  rw [op, ite_eq_left (by decide)]
  rv_block mapped
  rw [op, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

private theorem branchTest (mapped : Text.Mapped base activeCode m)
    (ex : TextAccess p base activeCode.size)
    (op : r 11 = 97) (active : r 24 = -1) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + -14604 ∧ t.mem = m ∧ t.regs 15 = 97 ∧
      ∀ j, j ≠ 15 → t.regs j = r j) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  rw [active, ite_eq_right (by decide)]
  rv_block mapped
  rw [op]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j a
  simp [put_apply, a]

private theorem activeNop (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size) (op : r 15 = 97) :
    CheckedArrives p ⟨base + 834, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 12 = 97 ∧
      ∀ j, j ≠ 12 → j ≠ 14 → t.regs j = r j) := by
  rv_block mapped
  rw [op, ite_eq_left (by decide)]
  rv_block mapped
  rw [op, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- In an active branch the charged OP_NOP reaches the table without
changing memory or the saved loop registers. -/
theorem routeNop (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size)
    (far : Text.Mapped (base + 15438) activeCode m)
    (exec : TextAccess p (base + 15438) activeCode.size)
    (op : r 11 = 97) (active : r 24 = -1) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 11 = 97 ∧ t.regs 12 = 97 ∧
      ∀ j, j ∉ [12, 14, 15] → t.regs j = r j) := by
  obtain ⟨⟨pc, a, heap⟩, first, target, same, keep⟩ := rangeTest mapped ex op
  dsimp only at target same keep
  subst pc heap
  obtain ⟨⟨pc, b, out⟩, second, addr, same, value, regs⟩ := branchTest far exec
    ((keep 11 (by decide) (by decide)).trans op) ((keep 24 (by decide) (by decide)).trans active)
  dsimp only at addr same value regs
  rw [BitVec.add_assoc] at addr
  change pc = base + 834 at addr
  subst pc out
  obtain ⟨t, third, dest, mem, arg, saved⟩ := activeNop mapped ex value
  have original (j : Nat) (a : j ≠ 12) (b : j ≠ 14) (c : j ≠ 15) : t.regs j = r j :=
    (saved j a b).trans ((regs j c).trans (keep j b c))
  refine ⟨t, first.trans (second.trans third), dest, mem,
    (original 11 (by decide) (by decide) (by decide)).trans op, arg, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  exact original j hj.1 hj.2.1 hj.2.2

end BtcLean.Impl.ISA.RV64.Eval
