import BtcLean.Impl.ISA.X86.ExecuteSigningStep

/-!
  # Testing the saved hash mode

  Checked claims:
  * The NONE and SINGLE modes reach their output-length checks.
    All other modes proceed directly to the input-slice test.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The preserved four-byte mode takes exactly one of three paths. -/
theorem signingSplit {mode : Word}
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (read : UserSpan p.readable sp 304) (top : r 4 = sp + 8)
    (kind : resize false (resize false (readLE m (sp + 52) 4)) = mode) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 443, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase +
        (if mode = 2 then 458 else if mode = 3 then 485 else 521) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.mem = m) := by
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  have low : (decide (mode.toNat < 1) || mode == 1) = true ↔ mode.toNat ≤ 1 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    change _ ∨ _ = 1 ↔ _
    omega
  simp only [resize, Bool.false_eq_true, ↓reduceIte] at kind
  erw [kind]
  by_cases first : mode.toNat ≤ 1
  · have two : mode ≠ 2 := by intro eq; rw [eq] at first; contradiction
    have three : mode ≠ 3 := by intro eq; rw [eq] at first; contradiction
    erw [ite_eq_left (low.mpr first), ite_eq_right two, ite_eq_right three]
    x86_block mapped
    split <;>
      exact ⟨(ex.2 521 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl⟩
  erw [ite_eq_right (mt low.mp first)]
  x86_block mapped
  erw [kind]
  by_cases none : mode = 2
  · rw [ite_eq_left none]
    erw [ite_eq_right (by rw [none]; decide)]
    exact ⟨(ex.2 458 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right none]
  erw [ite_eq_left (by simpa using none)]
  x86_block mapped
  erw [kind]
  by_cases one : mode = 3
  · rw [ite_eq_left one]
    erw [ite_eq_right (by rw [one]; decide)]
    exact ⟨(ex.2 485 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right one]
  erw [ite_eq_left (by simpa using one)]
  exact ⟨(ex.2 521 (by decide +kernel)).1, _, .refl, rfl, top, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
