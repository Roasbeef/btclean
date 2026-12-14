import BtcLean.Impl.ISA.X86.ExecuteEnabled
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.Btcd.RiscV.Text

/-!
  # The x86-64 disabled-opcode table

  Checked claims:
  * All 28 pointers from the linked executeOpcode table select the
    disabled or enabled branch according to the opcode.
  * The checked indirect jump reads the selected entry.
  * OP_EQUALVERIFY takes the enabled branch.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vm : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a
private theorem addZero (a : Word) : a + 0 = a := BitVec.add_zero a

open BtcLean.Impl.Btcd.RiscV.Text (text)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Inside the switch, these three ranges fall through to the
reserved-opcode test. All other entries report a disabled opcode. -/
def passesSwitch (n : Nat) : Bool :=
  decide (n = 130 ∨ 135 ≤ n ∧ n ≤ 140 ∨ 143 ≤ n ∧ n ≤ 148)

/-- This address is selected for the byte at index `i` in the switch. -/
def switchTarget (i : Nat) : Word :=
  btcdAMD64ExecuteOpcodeBase + if passesSwitch (126 + i) then 129 else 49

/-- Every pointer in the pinned table leads to the corresponding
disabled branch or to the common reserved-opcode checks. -/
theorem switchTargets :
    ∀ j : Fin 28, readLE (text btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets)
      (btcdAMD64ExecuteTargetsBase + word (8 * j.val)) 8 = switchTarget j.val := by
  decide +kernel

/-- The live table supplies the checked destination for the
selected byte, including both outcomes of the switch. -/
theorem switchRead (mapped : Mapped btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets m)
    {j : Nat} (bound : j < 28) :
    readLE m (btcdAMD64ExecuteTargetsBase + word (8 * j)) 8 = switchTarget j := by
  have size : 8 * j + 8 ≤ btcdAMD64ExecuteTargets.size := by
    change 8 * j + 8 ≤ 224
    omega
  exact (Btcd.RiscV.Text.readText (by decide +kernel) mapped _ _ size).trans
    (switchTargets ⟨j, bound⟩)

variable {op : UInt8}

/-- The indexed check reads the exact record byte and loads its
pointer before jumping to one of the two checked continuations. -/
theorem switchEntry (lo : 126 ≤ op.toNat) (hi : op.toNat ≤ 153)
    (table : Mapped btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets m)
    (access : UserSpan p.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size)
    (mapped : Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m)
    (ex : UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size)
    (read : UserSpan p.readable (r 3) 1) (byte : readLE m (r 3) 1 = op.toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ (fun t =>
      t.pc = switchTarget (op.toNat - 126) ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 2 = op.toBitVec.zeroExtend 64 ∧
      ∀ j, j ≠ 2 → j ≠ 8 → j ≠ 9 → t.regs j = r j) := by
  have eq : (op.toBitVec.zeroExtend 64 + -126).toNat = op.toNat - 126 := by
    rw [BitVec.toNat_add]
    change ((op.toBitVec.zeroExtend 64).toNat + 18446744073709551490) % 2 ^ 64 = _
    have : (op.toBitVec.zeroExtend 64).toNat = op.toNat := by simp
    omega
  x86_block mapped
  simp only [zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  rw [ite_eq_right (by
    rw [Bool.not_eq_true']
    apply Bool.ne_false_iff.mpr
    rw [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, eq]
    rcases lt_or_eq_of_le (show op.toNat - 126 ≤ 27 by omega) with lt|last
    · exact .inl lt
    exact .inr (BitVec.eq_of_toNat_eq (eq.trans last)))]
  x86_block mapped
  simp only [zeroAdd, addZero]
  have scale : (op.toBitVec.zeroExtend 64 + -126) <<< 3 = word (8 * (op.toNat - 126)) := by
    rw [← eq, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, word, BitVec.ofNat_mul,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  rw [scale, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc]
  have base : btcdAMD64ExecuteOpcodeBase + 38#64 + 7#64 + 3676979 = btcdAMD64ExecuteTargetsBase :=
    by decide
  rw [base, switchRead table (by omega)]
  refine ⟨access.field _ _ ?_, ?_, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  · change 8 * (op.toNat - 126) + 8 ≤ 224
    omega
  · change (switchTarget _).toNat < 2 ^ 47
    unfold switchTarget
    split <;> decide
  intro j x y z
  simp only [put_apply, ite_eq_right x, ite_eq_right y, ite_eq_right z]

/-- OP_EQUALVERIFY has index ten and passes the disabled-opcode check. -/
theorem enabledEqualVerify
    (table : Mapped btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets m)
    (access : UserSpan p.readable btcdAMD64ExecuteTargetsBase btcdAMD64ExecuteTargets.size) :
    EnabledAt p 136 m := by
  intro r f fs mapped ex read byte
  exact switchEntry (op := 136) (r := r) (by decide) (by decide) table access mapped ex read byte

end BtcLean.Impl.ISA.X86.Execute
