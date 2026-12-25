import BtcLean.Impl.ISA.RV64.ExecuteVerifierMaker
import BtcLean.Impl.ISA.RV64.ExecuteVerifierZero

/-!
  # The RV64 verifier constructor's result test

  Checked claims:
  * The register tag selects the two clear sites.
  * Both paths retain the error words and establish the 288-byte
    destination and the end of its loop.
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

variable {w : Bool} {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- Testing the returned tag puts the clear limit in x7 on success
and x6 on failure. The original error pair remains available. -/
theorem verifierTest
    (mapped : Mapped (makerBase w) (maker w) m)
    (ex : TextAccess p (makerBase w) (maker w).size)
    (top : r 2 = sp) (src : r 6 = sp + 64) (ok : Bool)
    (test : r 22 = 0 ↔ ok = true) :
    CheckedArrives p ⟨makerBase w + 282, r, m⟩ (fun t =>
      t.pc = makerBase w + (if ok then 370 else 294) ∧
      t.mem = m ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 5 = sp + 296 ∧
      (if ok then t.regs 7 else t.regs 6) = sp + 296 + word 256 ∧
      (ok = true → t.regs 6 = sp + 64) ∧ t.regs 22 = r 22 ∧ t.regs 23 = r 23) := by
  cases w <;> dsimp only [makerBase, maker] at *
  all_goals
    rv_block mapped
    cases ok
    · have nonzero : r 22 ≠ 0 := fun h => by cases test.mp h
      simp only [beq_iff_eq, nonzero, Bool.false_eq_true, ↓reduceIte, BitVec.reduceAdd]
      rv_block mapped 294
      simp only [top, BitVec.reduceAdd]
      exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, False.elim, rfl, rfl⟩
    have nil := test.mpr rfl
    simp only [beq_iff_eq, nil, ↓reduceIte, BitVec.reduceAdd]
    rv_block mapped 370
    simp only [top, BitVec.reduceAdd]
    exact ⟨_, .refl, rfl, rfl, top, rfl, rfl, rfl, fun _ => src, nil, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
