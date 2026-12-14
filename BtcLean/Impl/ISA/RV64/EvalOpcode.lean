import BtcLean.Impl.ISA.RV64.EvalTable
import BtcLean.Impl.ISA.RV64.EvalNopRoute
import BtcLean.Impl.ISA.RV64.EvalSeparator

/-!
  # Active base Script after a successful RV64 token read

  The interpreter first checks the return value and data size.
  It charges opcodes above OP_16 before looking for disabled
  instructions. OP_CODESEPARATOR has a separate base-version
  entry. The selector bounds its index before reading the table.

  Checked claims:
  * After a successful read of at most 520 bytes, for every opcode
    and initial count at most 201 the active base interpreter reaches
    the selected branch with the correct memory update.
  * With SCRIPT_VERIFY_CONST_SCRIPTCODE off and the current branch
    active, only OP_CODESEPARATOR may change s9 and s10 here.
  * The opcode remains in a1. It is also in a2 for the ordinary data
    and table handlers, including the default table target.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word}
  {count : Nat} {op : UInt8}

/-- After charging an operation the disabled test takes priority,
then the special separator path, then the table selector. -/
def chargedOffset (op : UInt8) : Word :=
  if (Script.Opcode.ofByte op).isDisabled then 858
  else if op.toNat = 171 then 5192
  else handlerOffset (op.toNat - 79)

/-- The next handler or error location in active base Script. -/
def opcodeOffset (op : UInt8) (count : Nat) : Word :=
  if op.toNat ≤ 78 then 1146
  else if op.toNat ≤ 96 then handlerOffset (op.toNat - 79)
  else if count < 201 then chargedOffset op else 742

/-- The normal data and table paths both copy the opcode into a2. -/
def CopiesOpcode (op : UInt8) (count : Nat) : Prop :=
  op.toNat ≤ 96 ∨
    (count < 201 ∧ (Script.Opcode.ofByte op).isDisabled = false ∧ op.toNat ≠ 171)

/-- Every path leaves the opcode in a1. Data and table paths also leave
it in a2. Only the direct separator path may change s9 and s10. -/
def DispatchRegs (op : UInt8) (count : Nat) (r s : Nat → Word) : Prop :=
  s 11 = word op.toNat ∧ (CopiesOpcode op count → s 12 = word op.toNat) ∧
  ∀ j, j ∉ [8, 11, 12, 13, 14, 15] →
    (op.toNat = 171 → count < 201 → j ≠ 25 ∧ j ≠ 26) → s j = r j

private theorem afterCharge (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : (Script.Opcode.ofByte op).isDisabled = false → op.toNat ≠ 171 →
      op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (arg : r 11 = word op.toNat) (active : r 24 = -1) (high : 96 < op.toNat)
    (policy : op.toNat = 171 → readLE m (r 2 + 56) 8 &&& 0x10000 = 0)
    (mask : readLE m (r 2 + 64) 8 = enabledMask) (room : count < 201) :
    CheckedArrives p ⟨base + 432, r, m⟩ (fun t =>
      t.pc = base + chargedOffset op ∧ t.mem = m ∧ DispatchRegs op count r t.regs) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at code fetch
  have span : TextAccess p base body.size := ⟨ex.1, fetch⟩
  unfold chargedOffset
  by_cases bad : (Script.Opcode.ofByte op).isDisabled = true
  · rw [ite_eq_left bad]
    obtain ⟨t, path, dest, same, regs⟩ := disabledBranch code span access aligned arg mask bad
    refine ⟨t, path, dest, same, (regs 11 (by decide) (by decide)).trans arg, ?_, ?_⟩
    · simp [CopiesOpcode, Nat.not_le_of_lt high, bad]
    intro j hj _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    exact regs j hj.2.2.2.2.1 hj.2.2.2.2.2
  rw [ite_eq_right bad]
  by_cases special : op.toNat = 171
  · rw [ite_eq_left special]
    have sep : r 11 = 171 := by rw [arg, special]; rfl
    obtain ⟨t, path, dest, same, _, _, _, _, regs⟩ :=
      separator code span access aligned sep active (policy special)
    refine ⟨t, path, dest, same, (regs 11 (by decide)).trans arg, ?_, ?_⟩
    · simp [CopiesOpcode, special]
    intro j hj extra
    obtain ⟨j25, j26⟩ := extra special room
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    exact regs j (by simp [hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2, j25, j26])
  rw [ite_eq_right special]
  obtain ⟨far, exec⟩ :=
    executableWindow image ex activeCode_eq (by decide) (by decide) (by decide +kernel)
  obtain ⟨⟨pc, a, out⟩, first, addr, same, value, copy, keep⟩ :=
    routeEnabled code span far exec access aligned mask arg active high special
      (Bool.eq_false_iff.mpr bad)
  dsimp only at addr same value copy keep
  subst pc out
  have selector : a 11 = word (79 + (op.toNat - 79)) := by
    rw [show 79 + (op.toNat - 79) = op.toNat by omega]
    exact value
  have bound := op.toNat_lt
  obtain ⟨t, last, dest, mem, regs, _⟩ :=
    tableTarget image ex tab (read (Bool.eq_false_iff.mpr bad) special) selector (by omega)
  refine ⟨t, first.trans last, dest, mem, (regs 11 (by decide) (by decide) (by decide)).trans value,
    fun _ => (regs 12 (by decide) (by decide) (by decide)).trans copy, ?_⟩
  intro j hj _
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨_, _, j12, j13, j14, j15⟩ := hj
  exact (regs j j13 j14 j15).trans (keep j (by simp [j12, j14, j15]))

/-- On the active base path the linked interpreter reaches the selected
handler for every opcode. Only a counted operation changes memory. -/
theorem dispatchOpcode (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (safe : DisjointRead (r 2) 1744 base coreRV64EvalScript.size)
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (away : DisjointRead (r 2) 1744 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : 78 < op.toNat → CopiesOpcode op count →
      op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4)
    (access : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520)
    (arg : readLE m (r 2 + 204) 4 = word op.toNat)
    (policy : op.toNat = 171 → readLE m (r 2 + 56) 8 &&& 0x10000 = 0)
    (mask : readLE m (r 2 + 64) 8 = enabledMask)
    (old : readLE m (r 2 + 72) 8 = word count) (limit : count ≤ 201) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + opcodeOffset op count ∧
      t.mem = (if 96 < op.toNat then charged m (r 2) count else m) ∧
      DispatchRegs op count r t.regs) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have span := region_span ex.2 fits
  have sep := region_apart safe fits
  rw [BitVec.add_zero] at code span sep
  have run : TextAccess p base body.size := ⟨ex.1, span⟩
  have bound := op.toNat_lt
  by_cases high : 96 < op.toNat
  case neg =>
    obtain ⟨⟨pc, a, out⟩, first, dest, val, copy, mem, saved⟩ :=
      afterRead code access aligned success version active size arg (by omega) run
    dsimp only at dest val copy mem saved
    subst pc out
    rw [opcodeOffset, ite_eq_right high, ite_eq_left (by omega : op.toNat ≤ 96)]
    by_cases push : op.toNat ≤ 78
    · rw [ite_eq_left push]
      rw [ite_eq_right (Nat.not_lt_of_ge push)] at first
      refine ⟨_, first, rfl, rfl, val, fun _ => copy, ?_⟩
      intro j hj _
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      obtain ⟨j8, j11, j12, _, j14, j15⟩ := hj
      exact saved j (by simp [j8, j11, j12, j14, j15])
    rw [ite_eq_right push]
    rw [ite_eq_left (by omega)] at first
    have selector : a 11 = word (79 + (op.toNat - 79)) := by
      rw [show 79 + (op.toNat - 79) = op.toNat by omega]
      exact val
    obtain ⟨t, last, dest, mem, regs, _⟩ :=
      tableTarget image ex tab (read (by omega) (.inl (by omega))) selector (by omega)
    refine ⟨t, first.trans last, dest, mem, (regs 11 (by decide) (by decide) (by decide)).trans val,
      fun _ => (regs 12 (by decide) (by decide) (by decide)).trans copy, ?_⟩
    intro j hj _
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j8, j11, j12, j13, j14, j15⟩ := hj
    exact (regs j j13 j14 j15).trans (saved j (by simp [j8, j11, j12, j14, j15]))
  obtain ⟨⟨pc, a, out⟩, first, dest, val, mem, saved⟩ :=
    charge code sep access write aligned success version size arg high
      (Nat.le_of_lt_succ bound) old limit run
  dsimp only at dest val mem saved
  subst pc out
  rw [opcodeOffset, ite_eq_right (by omega : ¬op.toNat ≤ 78),
    ite_eq_right (Nat.not_le_of_lt high), ite_eq_left high]
  have kept (j : Nat) (hj : j ∉ [8, 11, 12, 13, 14, 15]) : a j = r j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨j8, j11, _, _, j14, j15⟩ := hj
    exact saved j (by simp [j8, j11, j14, j15])
  by_cases room : count < 201
  case neg =>
    rw [ite_eq_right room] at first ⊢
    refine ⟨_, first, rfl, rfl, val, ?_, fun j hj _ => kept j hj⟩
    simp [CopiesOpcode, Nat.not_le_of_lt high, room]
  rw [ite_eq_left room] at first ⊢
  have full := image.afterStore 8 (word (count + 1)) (safe.storeField 72 8 (by decide))
  have table := tab.afterStore 8 (word (count + 1)) (away.storeField 72 8 (by decide))
  have bits : readLE (charged m (r 2) count) (r 2 + 64) 8 = enabledMask := by
    simp (disch := decide) only [charged, DisjointRead.read_field, mask]
  have off (special : op.toNat = 171) :
      readLE (charged m (r 2) count) (r 2 + 56) 8 &&& 0x10000 = 0 := by
    simp (disch := decide) only [charged, DisjointRead.read_field, policy special]
  have stack := saved 2 (by decide)
  obtain ⟨t, last, endPC, same, op1, op2, regs⟩ :=
    afterCharge full ex table
      (fun good normal => read (by omega) (.inr ⟨room, good, normal⟩))
      (stack.symm ▸ access) (stack.symm ▸ aligned) val ((saved 24 (by decide)).trans active)
      high (stack.symm ▸ off) (stack.symm ▸ bits) room
  exact ⟨t, first.trans last, endPC, same, op1, op2,
    fun j hj rest => (regs j hj rest).trans (kept j hj)⟩

end BtcLean.Impl.ISA.RV64.Eval
