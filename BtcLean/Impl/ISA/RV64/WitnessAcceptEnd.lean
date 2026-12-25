import BtcLean.Impl.ISA.RV64.WitnessAcceptCode
import BtcLean.Impl.ISA.SavedStackImages

/-!
  # The end of verifyWitnessProgram for a later version on RV64

  After the check of the main stack the function looks at the version again.

  Checked claims:
  * For a version from 2 to 16 the function returns nil.
  * For version 1 it asks for a copy of the main stack, as for a witness script.
  * It also returns nil for a program of version 1 before Taproot.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f vm prog link : Word} {size n : Nat}

/-- The return before Taproot. -/
theorem nil_unready (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link) (read : Span p.readable f 432)
    (align : f.toNat % 8 = 0) : Leaves p f 384 link (· = 0) ⟨verify + word 1180, r, m⟩ := by
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1180 12
  time_return

/-- The return for a version from 2 to 16. -/
theorem nil_later (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (saved : readLE m (f + 392) 8 = vm) (stored : Stored p m vm prog size n) (many : 2 ≤ n)
    (small : n < 2 ^ 63) (home : readLE m f 8 = link) (even : link &&& ~~~1 = link)
    (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    Leaves p f 384 link (· = 0) ⟨verify + word 1474, r, m⟩ := by
  obtain ⟨span, lined, first, there, long, version⟩ := stored
  have one := word_minus small (c := 1) (by decide) (by omega)
  have none : word n ≠ 0 := fun eq => word_minus small (c := 0) (by decide) (by omega) (by
    rw [eq]
    rfl)
  subst home
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1474 124
  simp only [stack, saved, first]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot span lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [version]
  refine ⟨Spend.rvSlot span lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [bne_iff_ne]; exact one)]
  rv_block mapped
  rw [ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [version]
  refine ⟨Spend.rvSlot span lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by rw [bne_iff_ne]; exact none)]
  rv_block mapped
  time_return

/-- For version 1 the function asks for a copy of the main stack. -/
theorem copies (run : TextAccess p verify btcdRV64VerifyWitnessProgram.size)
    (image : Mapped verify btcdRV64VerifyWitnessProgram m) (stack : r 2 = f)
    (saved : readLE m (f + 392) 8 = vm) (stored : Stored p m vm prog size 1)
    (depth : readLE m (vm + 296) 8 = 1) (read : Span p.readable f 432) (align : f.toNat % 8 = 0) :
    CheckedArrives p ⟨verify + word 1474, r, m⟩ fun t =>
      t.pc = btcdRV64GetStackBase ∧ t.regs 1 = verify + 1580 ∧ t.regs 2 = f ∧
        t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.mem = m := by
  obtain ⟨span, lined, first, there, long, version⟩ := stored
  numeric_piece btcdRV64VerifyWitnessProgram btcdRV64VerifyWitnessProgramBase 1474 106
  simp only [stack, saved, first]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide),
    Spend.rvSlot span lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by simpa using there)]
  rv_block mapped
  simp only [version]
  refine ⟨Spend.rvSlot span lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [depth]
  refine ⟨Spend.rvSlot span lined (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessStart
