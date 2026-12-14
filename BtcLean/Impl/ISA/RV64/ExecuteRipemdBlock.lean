import BtcLean.Impl.ISA.RV64.ExecuteRipemdBytes

/-!
  # Joining successive RV64 digest copies

  Checked claims:
  * A fresh eight-byte destination range leaves the earlier bytes intact.
  * The checked body advances both cursors by eight and branches
    exactly when the input cursor has bytes left.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {sp src dst : Word} {n i : Nat}

/-- Appending an eight-byte copy preserves the entire earlier prefix. -/
theorem appendEight (prior : Prefix m heap src dst 32 i)
    (room : i + 8 ≤ 32) (apart : DisjointRead dst 32 src 32)
    (part : Prefix heap out (src + word i) (dst + word i) 8 8) :
    Prefix m out src dst 32 (i + 8) := by
  refine ⟨fun a k gap => (part.1 a k (gap.storeField i 8 room)).trans (prior.1 a k gap), ?_⟩
  intro j hj
  by_cases earlier : j < i
  · have gap : DisjointRead (dst + word i) 8 dst i := by
      intro k hk
      rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.toNat_sub,
        word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    exact (part.1.byte gap earlier).trans (prior.2 j earlier)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt earlier)
  have eq := part.2 k (by omega)
  rw [BitVec.add_assoc, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at eq
  exact eq.trans (prior.1.byte apart (by omega))

/-- The actual update and branch at +202 choose the next iteration
until all four groups have passed through the checked body. -/
theorem ripemdNext (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (bound : i < 4) (stop : r 6 = src + word 32)
    (source : r 7 = src + word (8 * i)) (dest : r 10 = dst + word (8 * i)) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 202, r, m⟩ (fun t =>
      t.pc = (if i + 1 < 4 then btcdRV64Hash160Base + 138 else btcdRV64Hash160Base + 210) ∧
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
    rfl
  rw [ite_eq_right small, ite_eq_right (by omega)]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
