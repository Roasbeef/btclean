import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
# The test for the outpoint of a coinbase

`CheckInputScripts` returns at once for a coinbase. For a transaction with one input it reads the
32 bytes of the previous hash in groups of four bytes.

Checked claims:

* `leads_prevoutScan`: the scan stops at offset 1430 if a byte is not zero, and at offset 1714 if
  all bytes are zero.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {u : Nat → Word} {m : Memory} {t : Word}

/-- The scan from the group `k` on. The record of the input is at `t`. -/
theorem leads_prevoutScan (code : Loaded p (CoreConnectRV64.image .checkInputScripts) m)
    (shown : Shown p.readable 1 (t, 32)) (k : Nat) (short : k < 8)
    (u13 : u 13 = t + 32#64) (u15 : u 15 = t + BitVec.ofNat 64 (4 * k)) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 1420#64, u, m⟩ fun out =>
      out.mem = m ∧ Keeps [1, 2, 3, 4, 6, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] out.regs u ∧
        (out.pc = coreRV64CheckInputScriptsBase + 1430#64 ∧
            (∃ i < 32, m (t + BitVec.ofNat 64 i) ≠ 0) ∨
          out.pc = coreRV64CheckInputScriptsBase + 1714#64 ∧
            ∀ i, 4 * k ≤ i → i < 32 → m (t + BitVec.ofNat 64 i) = 0) := by
  have byte (a : Word) : Btcd.RiscV.readLE m a 1 = 0#64 ↔ m a = 0 := by
    rw [Btcd.RiscV.readLE, Btcd.RiscV.readLE]
    change 0 ||| (m (a + 0#64)).zeroExtend 64 <<< (8 * 0) = 0#64 ↔ m a = 0
    rw [BitVec.add_zero]
    bv_decide
  induction h : 8 - k generalizing k u with
  | zero => omega
  | succ n ih =>
    have at_ (j : Nat) : t + BitVec.ofNat 64 (4 * k + j) =
        t + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have found (j : Nat) (lt : j < 4) (nonzero :
        ¬Btcd.RiscV.readLE m (t + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) 1 = 0#64) :
        ∃ i < 32, m (t + BitVec.ofNat 64 i) ≠ 0 :=
      ⟨4 * k + j, by omega, fun zero => nonzero ((byte _).mpr (at_ j ▸ zero))⟩
    have zero (j : Nat)
        (zero : Btcd.RiscV.readLE m (t + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) 1 = 0#64) :
        m (t + BitVec.ofNat 64 (4 * k + j)) = 0 :=
      at_ j ▸ (byte _).mp zero
    have other (j : Nat) (lt : j < 4) :
        ¬t + 32#64 = t + (BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) := by
      bv_omega
    have next (j : Nat) : BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j =
        BitVec.ofNat 64 (4 * k + j) := (BitVec.ofNat_add _ _).symm
    rv_run code
    by_cases z0 : Btcd.RiscV.readLE m (t + BitVec.ofNat 64 (4 * k)) 1 = 0#64
    swap
    · rw [ite_eq_right z0]
      rv_run code
      rw [ite_eq_right (by bv_omega)]
      exact .done ⟨rfl, by rv_keeps, .inl ⟨rfl, found 0 (by decide)
        (by rwa [BitVec.add_zero])⟩⟩
    rw [ite_eq_left z0]
    rv_run code
    by_cases z1 : Btcd.RiscV.readLE m (t + (BitVec.ofNat 64 (4 * k) + 1#64)) 1 = 0#64
    swap
    · rw [ite_eq_right z1]
      rv_run code
      rw [ite_eq_right (other 1 (by decide))]
      exact .done ⟨rfl, by rv_keeps, .inl ⟨rfl, found 1 (by decide) (by rwa [BitVec.add_assoc])⟩⟩
    rw [ite_eq_left z1]
    rv_run code
    by_cases z2 : Btcd.RiscV.readLE m (t + (BitVec.ofNat 64 (4 * k) + 2#64)) 1 = 0#64
    swap
    · rw [ite_eq_right z2]
      rv_run code
      rw [ite_eq_right (other 2 (by decide))]
      exact .done ⟨rfl, by rv_keeps, .inl ⟨rfl, found 2 (by decide) (by rwa [BitVec.add_assoc])⟩⟩
    rw [ite_eq_left z2]
    rv_run code
    by_cases z3 : Btcd.RiscV.readLE m (t + (BitVec.ofNat 64 (4 * k) + 3#64)) 1 = 0#64
    swap
    · rw [ite_eq_right z3]
      rv_run code
      rw [ite_eq_right (other 3 (by decide))]
      exact .done ⟨rfl, by rv_keeps, .inl ⟨rfl, found 3 (by decide) (by rwa [BitVec.add_assoc])⟩⟩
    rw [ite_eq_left z3]
    have four : ∀ i, 4 * k ≤ i → i < 4 * k + 4 → m (t + BitVec.ofNat 64 i) = 0 := by
      intro i low high
      obtain ⟨j, rfl⟩ : ∃ j, i = 4 * k + j := ⟨i - 4 * k, by omega⟩
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact zero 0 (by rwa [BitVec.add_zero])
      · exact zero 1 (by rwa [BitVec.add_assoc])
      · exact zero 2 (by rwa [BitVec.add_assoc])
      · exact zero 3 (by rwa [BitVec.add_assoc])
    rv_run code
    by_cases last : k = 7
    · subst last
      rw [ite_eq_left (congrArg (t + ·) (by decide))]
      refine .done ⟨rfl, by rv_keeps, .inr ⟨rfl, fun i low high => four i low (by omega)⟩⟩
    · rw [ite_eq_right (by bv_omega)]
      refine (ih (k + 1) (by omega) (by rv_fact) (by rv_fact) (by omega)).mono ?_
      rintro out ⟨same, kept, result⟩
      refine ⟨same, keeps_after kept (by rv_keeps), result.imp_right fun ⟨at_, rest⟩ =>
        ⟨at_, fun i low high => ?_⟩⟩
      by_cases here : i < 4 * k + 4
      · exact four i low here
      · exact rest i (by omega) high

end BtcLean.Impl.ISA.RV64.Chain
