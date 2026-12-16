import BtcLean.Impl.ISA.RV64.ExecuteWireDigestEight

/-!
  # The RV64 digest copy back edges

  Checked claims:
  * Both measured cursor tests return to the start exactly while the prefix is short.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

open BtcLean.Impl.ISA.Core.Copy (Prefix)
open BtcLean.Impl.ISA.Tokenizer

variable {site src dst g : Word} {i : Nat}

/-- The actual update and branch after eight transfers choose the next iteration
until all four groups have passed through the checked body. -/
theorem driverNext (mapped : Mapped site driverBytes m)
    (ex : TextAccess p site driverBytes.size)
    (bound : i < 4) (stop : r 6 = src + word 32)
    (source : r 8 = src + word (8 * i)) (dest : r 7 = dst + word (8 * i)) :
    CheckedArrives p ⟨site + 64, r, m⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 72) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = src + word (8 * (i + 1)) ∧ t.regs 7 = dst + word (8 * (i + 1)) ∧
      t.mem = m) := by
  rv_block mapped
  have inc : word (8 * i) + 8 = word (8 * (i + 1)) := by
    rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
    rfl
  simp only [stop, source, dest, BitVec.add_assoc, inc]
  refine ⟨_, .refl, ?_, rfl, rfl, stop, rfl, rfl, rfl⟩
  have eq := Core.Copy.ptr_eq src (n := 32) (i := 8 * (i + 1)) (by decide) (by omega)
  simp only [bne_iff_ne, Ne, eq]
  by_cases small : i + 1 < 4
  · rw [ite_eq_left small, ite_eq_left (by omega)]
    change site + (0 : Word) = site
    exact BitVec.add_zero site
  rw [ite_eq_right small, ite_eq_right (by omega)]
  rfl

/-- The actual update and branch after eight transfers choose the next iteration
until all four groups have passed through the checked body. -/
theorem signerNext (mapped : Mapped site signerBytes m)
    (ex : TextAccess p site signerBytes.size)
    (bound : i < 4) (stop : r 6 = src + word 32)
    (source : r 7 = src + word (8 * i)) (dest : r 10 = dst + word (8 * i)) :
    CheckedArrives p ⟨site + 64, r, m⟩ (fun t =>
      t.pc = (if i + 1 < 4 then site else site + 72) ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 6 = r 6 ∧
      t.regs 7 = src + word (8 * (i + 1)) ∧ t.regs 10 = dst + word (8 * (i + 1)) ∧
      t.mem = m) := by
  rv_block mapped
  have inc : word (8 * i) + 8 = word (8 * (i + 1)) := by
    rw [Nat.mul_succ, word, word, BitVec.ofNat_add]
    rfl
  simp only [stop, source, dest, BitVec.add_assoc, inc]
  refine ⟨_, .refl, ?_, rfl, rfl, stop, rfl, rfl, rfl⟩
  have eq := Core.Copy.ptr_eq src (n := 32) (i := 8 * (i + 1)) (by decide) (by omega)
  simp only [bne_iff_ne, Ne, eq]
  by_cases small : i + 1 < 4
  · rw [ite_eq_left small, ite_eq_left (by omega)]
    change site + (0 : Word) = site
    exact BitVec.add_zero site
  rw [ite_eq_right small, ite_eq_right (by omega)]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
