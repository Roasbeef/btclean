import BtcLean.Impl.ISA.RV64.ExecuteChecks

/-!
  # RV64 execution checks for high opcode bytes

  The linked disabled set ends with OP_RSHIFT (153).

  Checked claims:
  * The byte stored at the live opcode record passes the disabled and
    reserved tests for bytes 135 through 140 and for bytes at least 154.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp vm data val : Word}

/-- Bytes above OP_RSHIFT pass both rejection tests, with the
original argument registers and caller context intact. -/
theorem upperOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (high : 154 ≤ val.toNat) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = val ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  have diff {x : Word} (low : x.toNat < 154) : x ≠ val := fun eq => by subst x; omega
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte]
  iterate 2
    rw [ite_eq_left (by
      apply decide_eq_true
      simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat]
      omega)]
    rv_block mapped
  rw [ite_eq_right (by
    intro cond
    have h := of_decide_eq_true cond
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at h
    omega)]
  iterate 2
    rv_block mapped
    rw [ite_eq_right (by rw [beq_iff_eq]; exact diff (by decide))]
    rv_block mapped
    rw [ite_eq_left (by rw [bne_iff_ne]; exact diff (by decide))]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The linked disabled-opcode tree also accepts bytes 135 through
140, including OP_EQUALVERIFY, with the original arguments intact. -/
theorem middleOpcode (mapped : Mapped btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode m)
    (ex : TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
    (read : DataAccess p.readable (r 11) 1) (byte : readLE m (r 11) 1 = val)
    (lo : 135 ≤ val.toNat) (hi : val.toNat ≤ 140) :
    CheckedArrives p ⟨btcdRV64ExecuteOpcodeBase + 48, r, m⟩ (fun t =>
      t.pc = btcdRV64ExecuteOpcodeBase + 334 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = val ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.mem = m) := by
  have diff {x : Word} (out : x.toNat < 135 ∨ 140 < x.toNat) : x ≠ val := by
    intro same
    rw [same] at out
    omega
  rv_block mapped
  refine ⟨read, ?_⟩
  rw [byte, ite_eq_left (by
    apply decide_eq_true
    simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat]
    omega)]
  iterate 2
    rv_block mapped
    rw [ite_eq_right (by
      intro cond
      have h := of_decide_eq_true cond
      simp only [BitVec.ofNat_eq_ofNat, BitVec.reduceToNat] at h
      omega)]
  iterate 2
    rv_block mapped
    rw [ite_eq_right (by rw [beq_iff_eq]; exact diff (by decide))]
  rv_block mapped
  rv_block mapped
  rw [ite_eq_right (by rw [beq_iff_eq]; exact diff (by decide))]
  rv_block mapped
  rw [ite_eq_left (by rw [bne_iff_ne]; exact diff (by decide))]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
