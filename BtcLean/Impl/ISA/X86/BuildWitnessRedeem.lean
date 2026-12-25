import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.PushOnlyImages
import BtcLean.Impl.ISA.X86.BuildWitnessCall

/-!
  # btcd's buildWitnessProgram looks at the redeem script on x86-64

  For a P2SH input, buildWitnessProgram takes the last data push of the input
  script and tests it for a witness program.

  Checked claims:
  * The helper calls IsPushOnlyScript and finalOpcodeData with the input script.
  * It calls IsWitnessProgram with a last push that is not empty.
  * Without a program and without a witness it returns a nil error.
-/

namespace BtcLean.Impl.ISA.X86.BuildWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {sp vm data len cap bp ra fs : Word}

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

/-- For a P2SH input with an input script that is not empty, the helper calls
IsPushOnlyScript. -/
theorem callPushOnly
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (no : r 0 = 0) (recv : readLE m (sp + 104#64) 8 = vm)
    (marker : UserSpan p.readable (vm + 82) 1) (marked : readLE m (vm + 82) 1 = 1)
    (at₁ : readLE m (sp + 112#64) 8 = data) (at₂ : readLE m (sp + 120#64) 8 = len)
    (at₃ : readLE m (sp + 128#64) 8 = cap) (some : len ≠ 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 84, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PushOnlyBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = data ∧ t.regs 3 = len ∧
      t.regs 1 = cap ∧ t.mem = storeLE 8 m sp (btcdAMD64BuildWitnessProgramBase + 245)) := by
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, recv]
  refine ⟨Spend.xSlot read (by decide), marker, ?_⟩
  rw [marked, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, at₂]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by simpa using some)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, at₁, at₃,
    BitVec.sub_eq_add_neg, BitVec.reduceNeg, BitVec.add_zero]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- For an empty input script, the helper finds no program. -/
theorem skipPushOnly
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161)
    (stack : r 4 = sp + 8) (no : r 0 = 0) (recv : readLE m (sp + 104#64) 8 = vm)
    (marker : UserSpan p.readable (vm + 82) 1) (marked : readLE m (vm + 82) 1 = 1)
    (at₂ : readLE m (sp + 120#64) 8 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 84, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BuildWitnessProgramBase + 501 ∧ t.regs 4 = sp + 8 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.mem = m) := by
  x86_block mapped
  rw [no, ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, recv]
  refine ⟨Spend.xSlot read (by decide), marker, ?_⟩
  rw [marked, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, at₂]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  x86_block mapped
  x86_block mapped
  refine ⟨?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- For a push-only input script, the helper calls finalOpcodeData. -/
theorem callFinal
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (write : UserSpan p.writable sp 161)
    (stack : r 4 = sp + 8) (yes : r 0 = 1)
    (at₁ : readLE m (sp + 112#64) 8 = data) (at₂ : readLE m (sp + 120#64) 8 = len)
    (at₃ : readLE m (sp + 128#64) 8 = cap) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 245, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64FinalOpcodeDataBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.regs 3 = data ∧
      t.regs 1 = len ∧ t.regs 7 = cap ∧
      t.mem = storeLE 8 m sp (btcdAMD64BuildWitnessProgramBase + 293)) := by
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, at₂, yes]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, at₁, at₃,
    BitVec.sub_eq_add_neg, BitVec.reduceNeg, BitVec.add_zero]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The words of the last push in the frame of the helper. -/
def heldData (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 40) len) (sp + 56) ptr) (sp + 48) cap

/-- If the last push is empty, there is no program. -/
theorem emptyData
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (write : UserSpan p.writable sp 161) (read : UserSpan p.readable sp 161)
    (stack : r 4 = sp + 8) (none : r 3 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 293, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BuildWitnessProgramBase + 501 ∧ t.regs 4 = sp + 8 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧
      t.mem = heldData m sp (r 0) 0 (r 1)) := by
  have safe := textAway write ex
  have initial : Framed m m sp 161 := fun _ _ _ => rfl
  x86_block mapped
  iterate 3
    simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    apply continueWrite mapped safe
    · exact Framed.write (by decide) (by assumption)
    intro image framed
    x86_block image
  rename_i image _
  rw [none] at image ⊢
  rw [ite_eq_right (by decide)]
  x86_block image
  x86_block image
  x86_block image
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- The helper tests a last push that is not empty for a witness program. -/
theorem testData
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (write : UserSpan p.writable sp 161) (stack : r 4 = sp + 8) (some : r 3 ≠ 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 293, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64IsWitnessProgramBase ∧ t.regs 4 = sp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧
      t.mem = storeLE 8 (heldData m sp (r 0) (r 3) (r 1)) sp
        (btcdAMD64BuildWitnessProgramBase + 327)) := by
  have safe := textAway write ex
  have initial : Framed m m sp 161 := fun _ _ _ => rfl
  x86_block mapped
  iterate 3
    simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
    apply continueWrite mapped safe
    · exact Framed.write (by decide) (by assumption)
    intro image framed
    x86_block image
  rename_i image _
  rw [ite_eq_left (by simpa using some)]
  x86_block image
  rw [show r 4 - 8 = sp by rw [stack]; exact BitVec.add_sub_cancel _ _]
  refine ⟨by simpa using write.field 0 8 (by decide), ?_, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩
  dsimp only
  decide

/-- If the redeem script is no witness program, the search ends. -/
theorem noProgram
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (stack : r 4 = sp + 8) (no : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64BuildWitnessProgramBase + 327, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64BuildWitnessProgramBase + 501 ∧ t.regs 4 = sp + 8 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.mem = m) := by
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, no]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide),
    Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), ?_, _, .refl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

/-- Without a program and without a witness the helper returns a nil error. -/
theorem leaveNone
    (mapped : Mapped btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram m)
    (ex : UserSpan p.executable btcdAMD64BuildWitnessProgramBase btcdAMD64BuildWitnessProgram.size)
    (read : UserSpan p.readable sp 161) (stack : r 4 = sp + 8) (none : r 0 = 0)
    (empty : readLE m (sp + 160#64) 1 = 0) (saved : readLE m (sp + 88#64) 8 = bp)
    (dest : readLE m (sp + 96#64) 8 = ra) (canonical : ra.toNat < 2 ^ 47) :
    RunToRet (some p) ⟨btcdAMD64BuildWitnessProgramBase + 501, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 104 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = 0 ∧ t.regs 3 = 0 ∧ t.mem = m) := by
  have exec : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64BuildWitnessProgramBase
        btcdAMD64BuildWitnessProgram.size) := Need.some.mpr ex
  x86_block mapped
  rw [none, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, stack, BitVec.add_assoc, BitVec.reduceAdd, empty]
  refine ⟨Spend.xSlot read (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  x86_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, saved, dest]
  exact ⟨Spend.xSlot read (by decide), Spend.xSlot read (by decide), canonical, trivial, rfl,
    trivial⟩

end BtcLean.Impl.ISA.X86.BuildWitness
