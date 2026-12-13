import BtcLean.Impl.ISA.RV64.EvalCursor

/-!
  # The base-version RV64 dispatch after GetScriptOp

  The base-version interpreter already has the sign-extended opcode
  in a2 when it reaches the table. It bypasses the instruction which
  computes a2 for the other entry.

  Checked claims:
  * With an active branch and at most 520 bytes of push data, opcodes
    through OP_16 go to the data path or the table according to OP_PUSHDATA4.
  * The dispatch keeps both copies of the opcode and the saved loop state.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word} {n : Nat}

private theorem signed (bound : n ≤ 96) :
    let x := BitVec.ofNat 64 n
    (x.truncate 32).signExtend 64 = x ∧ x.toInt ≤ (96#64).toInt ∧
    ¬ x.toInt < (0#64).toInt ∧ ((78 : Word).toInt < x.toInt ↔ 78 < n) := by
  interval_cases n <;> decide

set_option maxHeartbeats 1400000 in
-- Check the payload length, opcode range and active-conditional branch.
/-- After a successful token read the active base-version path leaves
the opcode in a1 and a2. Opcodes above OP_PUSHDATA4 reach offset 1322,
while the push opcodes reach the minimal-push flag test. -/
theorem afterRead (mapped : Text.Mapped base body m)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520)
    (op : readLE m (r 2 + 204) 4 = BitVec.ofNat 64 n) (bound : n ≤ 96)
    (ex : TextAccess p base body.size) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = (if 78 < n then base + 1322 else base + 1146) ∧
      t.regs 11 = BitVec.ofNat 64 n ∧ t.regs 12 = BitVec.ofNat 64 n ∧
      t.mem = m ∧ ∀ j, j ∉ [8, 11, 12, 14, 15] → t.regs j = r j) := by
  obtain ⟨ext, le, nonneg, high⟩ := signed bound
  rv_block mapped
  rw [success, ite_eq_right (by decide)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simpa using size)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [version, op, ext, ite_eq_left (by decide)]
  rv_block mapped
  rw [ext, ite_eq_left (by simpa using le)]
  rv_block mapped
  rw [active, ite_eq_right (by decide)]
  rv_block mapped
  rw [ite_eq_left (by simpa using nonneg)]
  rv_block mapped
  simp only [decide_eq_true_eq, high, BitVec.reduceAdd]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j8, j11, j12, j14, j15⟩ := hj
  simp [put_apply, j8, j11, j12, j14, j15]

end BtcLean.Impl.ISA.RV64.Eval
