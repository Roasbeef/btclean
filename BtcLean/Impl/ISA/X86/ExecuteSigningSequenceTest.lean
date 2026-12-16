import BtcLean.Impl.ISA.X86.ExecuteSigningBlankStep

/-!
  # Both sequence loop guards

  Checked claims:
  * The current index is compared with the complete count before
    either mode chooses the selected sequence or the write path.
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

/-- Each mode's signed test exits at equality without any array read. -/
theorem signingSequenceExit (short : Bool)
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (done : r 0 = r 1) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if short then 897 else 832),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 521 ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  cases short <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    x86_block mapped
    rw [ite_eq_left (by simp [done])]
    exact ⟨(ex.2 521 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- At an earlier index both modes check the selected input.
The selected sequence skips the write and rejoins at the increment. -/
theorem signingSequenceChoose (short : Bool)
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (active : (r 0).toInt < (r 1).toInt) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + (if short then 897 else 832),
      r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase +
        (if r 0 = r 10 then (if short then 894 else 827) else (if short then 911 else 846)) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  cases short <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    x86_block mapped
    rw [ite_eq_right (by simpa using active)]
    x86_block mapped
    by_cases same : r 0 = r 10
    · rw [ite_eq_left (by simp [same]), ite_eq_left same]
      exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
    rw [ite_eq_right (by simp [Ne.symm same]), ite_eq_right same]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
