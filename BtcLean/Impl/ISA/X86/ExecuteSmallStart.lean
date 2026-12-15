import BtcLean.Impl.ISA.X86.ExecuteShortShift

/-!
  # The x86-64 short comparison entry

  Checked claims:
  * Distinct addresses and fewer than 64 bytes choose a scalar
    path, with no processor feature flag read.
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

variable {s t u v : State}

variable {n : Nat} {a b : Word}


/-- The common comparison return preserves the caller, reads the
return address from the stack and puts the bytewise result in AL. -/
def EqualExit (m : Memory) (r : Nat → Word) (fs a b : Word) (n : Nat) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧
  t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
  t.mem = m ∧ ((t.regs 0).truncate 8 = 1 ↔ ∀ j : Nat, j < n →
    m (a + word j) = m (b + word j)) ∧
  ((t.regs 0).truncate 8 = 0 ∨ (t.regs 0).truncate 8 = 1)

/-- The measured length selects the short path or the word loop
after the initial pointer identity test fails. -/
theorem smallStart (mapped : Mapped btcdAMD64MemEqualBase btcdAMD64MemEqual m)
    (ex : UserSpan p.executable btcdAMD64MemEqualBase btcdAMD64MemEqual.size)
    (body : Mapped btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody m)
    (exec : UserSpan p.executable btcdAMD64MemEqualBodyBase btcdAMD64MemEqualBody.size)
    (distinct : a ≠ b) (left : r 0 = a) (right : r 3 = b) (len : r 1 = word n)
    (size : n < 64) :
    CheckedArrives p ⟨btcdAMD64MemEqualBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemEqualBodyBase + (if n < 8 then 274 else 224) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = m ∧
      t.regs 6 = a ∧ t.regs 7 = b ∧ t.regs 3 = word n) := by
  have count : (word n).toNat = n := by simp only [word, BitVec.toNat_ofNat]; omega
  x86_block mapped
  rw [left, right, ite_eq_left (by simp [distinct])]
  x86_block mapped
  x86_block body
  simp only [len, count, show (8 : Word).toNat = 8 from rfl]
  by_cases short : n < 8
  · rw [ite_eq_left (decide_eq_true short), ite_eq_left short]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, left, right, rfl⟩
  rw [ite_eq_right (by simpa using short), ite_eq_right short]
  x86_block body
  simp only [count, show (64 : Word).toNat = 64 from rfl, decide_eq_true size, ite_true]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, left, right, rfl⟩

/-- Writing AL replaces precisely its eight bits. -/
theorem equalLow (x y : Word) : (x &&& ~~~255 ||| y).truncate 8 = y.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

end BtcLean.Impl.ISA.X86.Execute
