import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.BuildWitnessRedeem

/-!
  # btcd's buildWitnessProgram takes a nested witness program on x86-64

  The redeem script of a P2SH input is a witness program. The input script must
  then be one push of the redeem script, in the shortest form. The helper builds
  this push and compares it with the input script.

  Checked claims:
  * The helper asks for the push of the redeem script.
  * If the lengths are equal, it compares the bytes.
  * If the bytes are equal, it takes the redeem script apart.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {sp data len cap ptr size most fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- For a witness program in the redeem script, the helper asks for its push. -/
theorem callCanonical
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (yes : r 0 = 1)
    (at₁ : readLE m (sp + 56#64) 8 = ptr) (at₂ : readLE m (sp + 40#64) 8 = size)
    (at₃ : readLE m (sp + 48#64) 8 = most) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 327, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CanonicalDataPushBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = ptr ∧ t.regs 3 = size ∧
      t.regs 1 = most ∧ t.mem = storeLE 8 m sp (btcdAMD64BuildWitnessProgramBase + 372)) := by
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, yes]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  rw [show r 4 - 8 = sp by rw [stack]; exact BitVec.add_sub_cancel _ _]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, at₁, at₂, at₃, rfl⟩
  dsimp only
  decide

/-- If the push has the length of the input script, the helper compares the bytes. -/
theorem callCompare
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (nil : r 7 = 0) (at₁ : readLE m (sp + 112#64) 8 = data)
    (at₂ : readLE m (sp + 120#64) 8 = len) (same : r 3 = len) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 372, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MemEqualBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = data ∧ t.regs 3 = r 0 ∧
      t.regs 1 = len ∧ t.mem = storeLE 8 m sp (btcdAMD64BuildWitnessProgramBase + 406)) := by
  x86_block mapped
  rw [nil, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, same, at₂]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by simp)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show sp + 8 - 8 = sp from BitVec.add_sub_cancel _ _]
  refine ⟨Spend.xSlot read (by decide), by simpa using write.field 0 8 (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, at₁, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- If the input script is the push of the redeem script, the helper takes the
redeem script apart. -/
theorem callNested
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (yes : (r 0).truncate 8 = 1)
    (at₁ : readLE m (sp + 56#64) 8 = ptr) (at₂ : readLE m (sp + 40#64) 8 = size)
    (at₃ : readLE m (sp + 48#64) 8 = most) (nonnull : ptr ≠ 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 406, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ExtractWitnessProgramInfoBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = ptr ∧ t.regs 3 = size ∧ t.regs 1 = most ∧
      t.mem = storeLE 8 m sp (btcdAMD64BuildWitnessProgramBase + 605)) := by
  x86_block mapped
  rw [ite_eq_right (by rw [yes]; decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, at₁, at₂, at₃]
  iterate 4 refine ⟨Spend.xSlot read (by decide), ?_⟩
  x86_block mapped
  rw [ite_eq_left (by simpa using nonnull)]
  x86_block mapped
  rw [show r 4 - 8 = sp by rw [stack]; exact BitVec.add_sub_cancel _ _]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.BuildWitness
