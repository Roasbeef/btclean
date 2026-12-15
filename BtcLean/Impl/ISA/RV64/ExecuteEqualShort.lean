import BtcLean.Impl.ISA.RV64.ExecuteEqualTail

/-!
  # The short comparison path in the RV64 Go runtime

  Checked claims:
  * Two distinct addresses and a positive count below 32 enter
    byte comparisons without visiting the vectorized path.
  * Each full group advances four bytes. The final one to three
    bytes are tested separately until the first mismatch.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

variable {a b : Word}

/-- The count selects the full group or the byte tail. -/
def shortSite (n : Nat) : Word := btcdRV64MemEqualBase + (if n < 4 then 328 else 270)

/-- Two different addresses and a count from one through 31 take
the short path, preserving both pointers and the exact count. -/
theorem shortStart (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (ptrs : r 10 ≠ r 11) (len : r 12 = word n) (positive : 0 < n) (small : n < 32) :
    CheckedArrives p ⟨btcdRV64MemEqualBase, r, m⟩ (fun t =>
      t.pc = shortSite n ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = m ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = word n ∧ t.regs 23 = 4) := by
  have test : ∀ i : Fin 32, (word i.val).toInt < (32#64).toInt := by decide +kernel
  have width : ∀ i : Fin 32, (word i.val).toInt < (4#64).toInt ↔ i.val < 4 := by
    decide +kernel
  rv_block mapped
  rw [ite_eq_left (bne_iff_ne.mpr ptrs)]
  rv_block mapped
  rw [len, ite_eq_right (by simpa using equalCount_ne positive small)]
  rv_block mapped
  rw [len, ite_eq_left (by exact decide_eq_true (test ⟨n, small⟩))]
  rv_block mapped
  rw [len]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, len, rfl⟩
  have eq : (word n).toInt < (4 : Word).toInt ↔ n < 4 := width ⟨n, small⟩
  simp only [shortSite, decide_eq_true_eq, eq]
  split_ifs <;> rfl

/-- A matching group advances by four and subtracts four from
the measured count, selecting the next group or the tail. -/
theorem shortAdvance (mapped : Mapped btcdRV64MemEqualBase btcdRV64MemEqual m)
    (ex : TextAccess p btcdRV64MemEqualBase btcdRV64MemEqual.size)
    (small : n < 32) (count : r 12 = word (n + 4)) (stride : r 23 = 4) :
    CheckedArrives p ⟨btcdRV64MemEqualBase + 318, r, m⟩ (fun t =>
      t.pc = shortSite n ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = m ∧ t.regs 10 = r 10 + 4 ∧ t.regs 11 = r 11 + 4 ∧
      t.regs 12 = word n ∧ t.regs 23 = 4) := by
  have width : ∀ i : Fin 32, (4#64).toInt ≤ (word i.val).toInt ↔ ¬i.val < 4 := by
    decide +kernel
  rv_block mapped
  rw [count, stride]
  have rem : word (n + 4) + (-4) = word n := by
    rw [word, BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [rem]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, stride⟩
  have eq : (4 : Word).toInt ≤ (word n).toInt ↔ ¬n < 4 := width ⟨n, small⟩
  simp only [shortSite, decide_eq_true_eq, eq]
  split_ifs <;> rfl

end BtcLean.Impl.ISA.RV64.Execute
