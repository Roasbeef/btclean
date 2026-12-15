import BtcLean.Impl.ISA.X86.ExecuteSigningCursor
import BtcLean.Impl.ISA.X86.ExecuteCloneActive

/-!
  # Selecting the input for the signing script

  Checked claims:
  * The active cursor follows the checked comparison against
    the input selected by the engine.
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

/-- The strict signed bound reaches the selected-index comparison
and only equality chooses the nonempty script. -/
theorem signingChoose
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (active : (r 0).toInt < (r 2).toInt) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 300, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + (if r 0 = r 10 then 314 else 377) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  rw [ite_eq_right (by simpa using active)]
  x86_block mapped
  by_cases h : r 0 = r 10
  · rw [ite_eq_right (by simp [h]), ite_eq_left h]
    exact ⟨(ex.2 314 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (by simp [Ne.symm h]), ite_eq_right h]
  exact ⟨(ex.2 377 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- Each branch rejoins at the increment and returns to the
signed comparison with all script registers unchanged. -/
theorem signingInc
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 297, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 300 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 + 1 ∧ t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧ t.mem = m) := by
  x86_block mapped 300
  exact ⟨(ex.2 300 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
