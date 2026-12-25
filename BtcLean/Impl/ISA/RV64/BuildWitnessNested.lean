import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.RV64.BuildWitnessRedeem

/-!
# btcd's buildWitnessProgram takes a nested witness program on RV64

The redeem script of a P2SH input is a witness program. The input script must then be
one push of the redeem script, in the shortest form. btcd's `buildWitnessProgram`
builds this push and compares it with the input script.

Checked claims:

* `callCanonical`: the function asks for the push of the redeem script.
* `callCompare`: if the lengths are equal, it compares the bytes.
* `callNested`: if the bytes are equal, it takes the redeem script apart.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {sp vm data len ptr size most : Word}

/-- For a witness program in the redeem script, the function asks for its push. -/
theorem callCanonical
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (yes : r 10 = 1) (at₁ : readLE m (sp + 56) 8 = ptr) (at₂ : readLE m (sp + 40) 8 = size)
    (at₃ : readLE m (sp + 48) 8 = most) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 264, r, m⟩ (fun t =>
      t.pc = btcdRV64CanonicalDataPushBase ∧ t.regs 1 = btcdRV64BuildWitnessProgramBase + 298 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = ptr ∧ t.regs 11 = size ∧
      t.regs 12 = most ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, yes, at₁, at₂, at₃]
  iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- If the push has the length of the input script, the function compares the bytes. -/
theorem callCompare
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (jump : Mapped btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline m)
    (jumpEx : TextAccess p btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (nil : r 13 = 0) (at₁ : readLE m (sp + 104) 8 = data) (at₂ : readLE m (sp + 112) 8 = len)
    (same : r 11 = len) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 298, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase ∧ t.regs 1 = btcdRV64BuildWitnessProgramBase + 324 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = data ∧ t.regs 11 = r 10 ∧
      t.regs 12 = len ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, at₂, same]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by simp)]
  rv_block mapped
  rw [stack, at₁]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  change CheckedArrives p ⟨btcdRV64MemEqualTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- If the input script is the push of the redeem script, the function takes the redeem
script apart. -/
theorem callNested
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (yes : r 10 = 1) (at₁ : readLE m (sp + 56) 8 = ptr) (at₂ : readLE m (sp + 40) 8 = size)
    (at₃ : readLE m (sp + 48) 8 = most) (nonnull : ptr ≠ 0) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 324, r, m⟩ (fun t =>
      t.pc = btcdRV64ExtractWitnessProgramInfoBase ∧
      t.regs 1 = btcdRV64BuildWitnessProgramBase + 498 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = ptr ∧ t.regs 11 = size ∧ t.regs 12 = most ∧ t.mem = m) := by
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, at₁, at₂, at₃]
  iterate 4 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [ite_eq_left (bne_iff_ne.mpr nonnull)]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.BuildWitness
