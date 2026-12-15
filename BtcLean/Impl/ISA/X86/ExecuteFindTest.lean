import BtcLean.Impl.ISA.X86.ExecuteFindReserve

/-!
  # The x86-64 length guard for deletion

  Checked claims:
  * The caller saves the cut, change flag and remaining length.
    The signed test skips comparison exactly when the pattern
    exceeds that remaining length.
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

variable {idx n : Nat} {flag : Word}

/-- The current cut, change flag and remaining width are saved
before the caller tests whether the pattern fits. -/
def findTestSaved (m : Memory) (sp : Word) (idx : Nat) (flag : Word) : Memory :=
  let m := storeLE 8 m (sp + 72) (word idx)
  let m := storeLE 1 m (sp + 55) flag
  storeLE 8 m (sp + 96) (word (25 - idx))

/-- The residual length is exact at every permitted cursor. -/
theorem findRest (bound : idx ≤ 25) : (25 : Word) - word idx = word (25 - idx) := by
  have sum : (25 : Word) = word (25 - idx) + word idx := by
    rw [word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel bound]
    rfl
  rw [sum, BitVec.add_sub_cancel]

/-- For a fitting pattern the linked branch selects the slice checks.
Otherwise it sets AX to zero and rejoins the comparison result test. -/
theorem findTest (mapped : Mapped btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete m)
    (ex : UserSpan p.executable btcdAMD64FindAndDeleteBase btcdAMD64FindAndDelete.size)
    (write : UserSpan p.writable sp 120) (top : r 4 = sp + 8)
    (width : r 2 = word n) (len : r 6 = 25) (pos : r 7 = word idx)
    (bit : r 8 = flag) (bound : idx ≤ 25) (small : n ≤ 523) :
    CheckedArrives p ⟨btcdAMD64FindAndDeleteBase + 356, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FindAndDeleteBase + (if idx + n ≤ 25 then 386 else 498) ∧
      t.mem = findTestSaved m sp idx flag ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.fsBase = fs ∧
      t.regs 2 = word n ∧ t.regs 3 = 25 ∧ t.regs 7 = word idx ∧
      (¬ idx + n ≤ 25 → t.regs 0 = 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, pos]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 (word idx) (safe.storeField 72 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, bit]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 1 flag (safe.storeField 55 1 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd, len, pos, findRest bound]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (word (25 - idx)) (safe.storeField 96 8 (by decide))
  x86_block m3
  rw [width, word_signed (by omega), word_signed (by omega)]
  by_cases fit : idx + n ≤ 25
  · rw [ite_eq_left (by simp; omega)]
    simp only [ite_eq_left fit]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl,
      width, rfl, pos, fun bad => (bad fit).elim⟩
  rw [ite_eq_right (by simp; omega)]
  x86_block m3
  simp only [ite_eq_right fit]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, top, rfl, rfl, rfl, rfl, rfl,
    width, rfl, pos, fun _ => rfl⟩

end BtcLean.Impl.ISA.X86.Execute
