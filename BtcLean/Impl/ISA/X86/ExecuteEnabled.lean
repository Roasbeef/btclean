import BtcLean.Impl.ISA.X86.ExecuteSecondToken

/-!
  # The x86-64 disabled-opcode test

  The opcode method branches around a 28-entry jump table on
  bytes below 126 and above 153. The rest of the count path
  starts at the same address for every enabled opcode.

  Checked claims:
  * Both outer ranges skip the table and preserve all the live
    arguments of executeOpcode.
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

/-- The checked disabled-opcode test rejoins at the reserved-byte
checks with the selected record byte and all live arguments. -/
def EnabledAt (p : Permissions) (op : UInt8) (m : Memory) : Prop :=
  ∀ {r : Nat → Word} {f : Flags} {fs : Word},
    Mapped btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode m →
    UserSpan p.executable btcdAMD64ExecuteOpcodeBase btcdAMD64ExecuteOpcode.size →
    UserSpan p.readable (r 3) 1 → readLE m (r 3) 1 = op.toBitVec.zeroExtend 64 →
    CheckedArrives p ⟨btcdAMD64ExecuteOpcodeBase + 23, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExecuteOpcodeBase + 129 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 2 = op.toBitVec.zeroExtend 64 ∧
      ∀ j, j ≠ 2 → j ≠ 8 → j ≠ 9 → t.regs j = r j)

/-- The checked opcode load and unsigned range check skip the
disabled table on the two outer ranges. -/
theorem enabledRange {op : UInt8} (range : op.toNat ≤ 125 ∨ 154 ≤ op.toNat) :
    EnabledAt p op m := by
  intro r f fs mapped ex read byte
  x86_block mapped
  simp only [zeroAdd, addZero, byte]
  refine ⟨read, ?_⟩
  have eq : (op.toBitVec.zeroExtend 64).toNat = op.toNat := by simp
  have byteBound := op.toNat_lt
  have high : (27 : Word).toNat < (op.toBitVec.zeroExtend 64 + -126).toNat := by
    rw [BitVec.toNat_add]
    change 27 < ((op.toBitVec.zeroExtend 64).toNat + 18446744073709551490) % 2 ^ 64
    omega
  rw [ite_eq_left (by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr (above high))]
  refine ⟨?_, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    decide
  intro j x y _
  simp only [put_apply, ite_eq_right x, ite_eq_right y]

end BtcLean.Impl.ISA.X86.Execute
