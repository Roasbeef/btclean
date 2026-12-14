import BtcLean.Impl.ISA.RV64.EvalSuccess
import BtcLean.Impl.ISA.RV64.EvalMask
import BtcLean.Impl.ISA.RV64.EvalDispatch

/-!
  # Routing counted RV64 opcodes to the jump table

  Enabled mask entries branch directly to the selector. Other bytes
  pass the OP_CODESEPARATOR test and an out-of-line check of the
  current conditional.

  Checked claims:
  * In active base Script every enabled, counted opcode except
    OP_CODESEPARATOR reaches the selector with the byte in a1 and a2.
  * OP_NOP takes the path outside the mask range.
  * These paths change only scratch registers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {base : Word} {n : Nat}

private def routeWindow := isa_region coreRV64EvalScript 15438 14

/-- The out-of-line active branch check in EvalScript. -/
def activeCode := routeWindow.val

/-- The active branch check comes from the linked EvalScript image. -/
theorem activeCode_eq : activeCode = region coreRV64EvalScript 15438 14 := routeWindow.property

private theorem insideMask (mapped : Text.Mapped base body m) (ex : TextAccess p base body.size)
    (arg : r 11 = word n) (active : r 24 = -1) (bound : n < 256)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (mask : readLE m (r 2 + 64) 8 = enabledMask)
    (small : (maskIndex n).toNat ≤ 27)
    (one : ¬ enabledMask.sshiftRight ((maskIndex n &&& 63).toNat) &&& 1 = 0) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 12 = word n ∧
      ∀ j, j ∉ [12, 14, 15] → t.regs j = r j) := by
  rv_block mapped
  rw [arg, ite_eq_right (by rw [decide_eq_true_eq]; exact Nat.not_lt_of_ge small)]
  rv_block mapped
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [mask, ite_eq_right (by rw [beq_iff_eq]; exact one)]
  rv_block mapped
  rw [active, ite_eq_left (by decide)]
  rv_block mapped 1322
  rw [arg, Tokenizer.extend_small (by omega)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp [put_apply, hj.1, hj.2.1, hj.2.2]

private theorem rangeTest (wide : 27 < (maskIndex n).toNat) (ordinary : n ≠ 171) (bound : n < 256)
    (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size) (op : r 11 = word n) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 15438 ∧ t.mem = m ∧
      ∀ j, j ≠ 14 → j ≠ 15 → t.regs j = r j) := by
  rv_block mapped
  rw [op, ite_eq_left (by rw [decide_eq_true_eq]; exact wide)]
  rv_block mapped
  rw [op, ite_eq_right (by
    rw [beq_iff_eq]
    intro eq
    have nat := congrArg BitVec.toNat eq
    simp [word] at nat
    omega)]
  rv_block mapped
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

private theorem branchTest (bound : n < 256) (mapped : Text.Mapped base activeCode m)
    (ex : TextAccess p base activeCode.size)
    (op : r 11 = word n) (active : r 24 = -1) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + -14604 ∧ t.mem = m ∧ t.regs 15 = word n ∧
      ∀ j, j ≠ 15 → t.regs j = r j) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  rw [active, ite_eq_right (by decide)]
  rv_block mapped
  rw [op, Tokenizer.extend_small (by omega)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j a
  simp [put_apply, a]

private theorem activeSelector (bound : n < 256) (high : 96 < n)
    (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size) (op : r 15 = word n) :
    CheckedArrives p ⟨base + 834, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 12 = word n ∧
      ∀ j, j ≠ 12 → j ≠ 14 → t.regs j = r j) := by
  rv_block mapped
  rw [op, ite_eq_left (by
    rw [decide_eq_true_eq, Tokenizer.word_signed (by omega)]
    change (0 : Int) ≤ n
    omega)]
  rv_block mapped
  rw [op, ite_eq_left (by
    rw [decide_eq_true_eq, Tokenizer.word_signed (by omega)]
    change (78 : Int) < n
    omega)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- After the count check, a byte outside the mask range other than
OP_CODESEPARATOR reaches the selector when the current branch is active. -/
private theorem outsideMask (wide : 27 < (maskIndex n).toNat)
    (ordinary : n ≠ 171) (bound : n < 256) (high : 96 < n)
    (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size)
    (far : Text.Mapped (base + 15438) activeCode m)
    (exec : TextAccess p (base + 15438) activeCode.size)
    (op : r 11 = word n) (active : r 24 = -1) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 11 = word n ∧ t.regs 12 = word n ∧
      ∀ j, j ∉ [12, 14, 15] → t.regs j = r j) := by
  obtain ⟨⟨pc, a, heap⟩, first, target, same, keep⟩ :=
    rangeTest wide ordinary bound mapped ex op
  dsimp only at target same keep
  subst pc heap
  obtain ⟨⟨pc, b, out⟩, second, addr, same, value, regs⟩ :=
    branchTest bound far exec
      ((keep 11 (by decide) (by decide)).trans op)
      ((keep 24 (by decide) (by decide)).trans active)
  dsimp only at addr same value regs
  rw [BitVec.add_assoc] at addr
  change pc = base + 834 at addr
  subst pc out
  obtain ⟨t, third, dest, mem, arg, saved⟩ := activeSelector bound high mapped ex value
  have original (j : Nat) (a : j ≠ 12) (b : j ≠ 14) (c : j ≠ 15) : t.regs j = r j :=
    (saved j a b).trans ((regs j c).trans (keep j b c))
  refine ⟨t, first.trans (second.trans third), dest, mem,
    (original 11 (by decide) (by decide) (by decide)).trans op, arg, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  exact original j hj.1 hj.2.1 hj.2.2

/-- After charging an enabled base opcode other than OP_CODESEPARATOR,
the active interpreter reaches the jump selector. Both paths preserve
memory and leave the opcode in a1 and a2. -/
theorem routeEnabled {op : UInt8} (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size)
    (far : Text.Mapped (base + 15438) activeCode m)
    (exec : TextAccess p (base + 15438) activeCode.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (mask : readLE m (r 2 + 64) 8 = enabledMask)
    (arg : r 11 = word op.toNat) (active : r 24 = -1)
    (high : 96 < op.toNat) (ordinary : op.toNat ≠ 171)
    (enabled : (Script.Opcode.ofByte op).isDisabled = false) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 11 = word op.toNat ∧ t.regs 12 = word op.toNat ∧
      ∀ j, j ∉ [12, 14, 15] → t.regs j = r j) := by
  by_cases small : (maskIndex op.toNat).toNat ≤ 27
  · have bit : ¬ enabledMask.sshiftRight ((maskIndex op.toNat &&& 63).toNat) &&& 1 = 0 := by
      intro zero
      have bad := (disabled_iff op).mpr ⟨small, zero⟩
      simp [enabled] at bad
    obtain ⟨t, path, dest, mem, val, keep⟩ :=
      insideMask mapped ex arg active op.toNat_lt access aligned mask small bit
    exact ⟨t, path, dest, mem, (keep 11 (by decide)).trans arg, val, keep⟩
  · exact outsideMask (Nat.lt_of_not_ge small) ordinary op.toNat_lt high mapped ex far exec
      arg active

/-- In an active branch the charged OP_NOP reaches the table without
changing memory or the saved loop registers. -/
theorem routeNop (mapped : Text.Mapped base body m)
    (ex : TextAccess p base body.size)
    (far : Text.Mapped (base + 15438) activeCode m)
    (exec : TextAccess p (base + 15438) activeCode.size)
    (op : r 11 = 97) (active : r 24 = -1) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + 1322 ∧ t.mem = m ∧ t.regs 11 = 97 ∧ t.regs 12 = 97 ∧
      ∀ j, j ∉ [12, 14, 15] → t.regs j = r j) :=
  outsideMask (n := 97) (by decide) (by decide) (by decide) (by decide)
    mapped ex far exec op active

end BtcLean.Impl.ISA.RV64.Eval
