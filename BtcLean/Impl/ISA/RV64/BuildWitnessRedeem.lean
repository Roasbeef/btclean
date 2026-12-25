import BtcLean.Impl.ISA.FinalDataImages
import BtcLean.Impl.ISA.PushOnlyImages
import BtcLean.Impl.ISA.RV64.BuildWitnessAbsent

/-!
# btcd's search for a nested witness program on RV64

`buildWitnessProgram` in btcd first tests the output script for a witness program. For a
P2SH input it then looks at the last push of the input script. The linked RV64 code
does this between offset 90 and offset 406 of the function.

Checked claims:

* `callPushOnly`: the code calls `IsPushOnlyScript` with the input script.
* `callFinal`: for a push-only script it calls `finalOpcodeData` with the same script.
* `emptyData`: an empty last push ends the search.
* `testData`: the code calls `IsWitnessProgram` with a last push that is not empty.
* `noProgram`: a last push that is no witness program ends the search.

Without a program, the end depends on the byte that says if the input has a
witness: the function returns a nil error or builds an error.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m : Memory} {sp vm data len cap bit : Word}

/-- The place where the function goes on when there is no program. The word is the
byte that says if the input has a witness. -/
def ending (bit : Word) : Word :=
  if bit = 0 then btcdRV64BuildWitnessProgramBase + 474 else btcdRV64BuildWitnessProgramBase + 418

/-- For a P2SH input with an input script that is not empty, the function calls
`IsPushOnlyScript`. -/
theorem callPushOnly
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (no : r 10 = 0) (recv : readLE m (sp + 96) 8 = vm)
    (marker : DataAccess p.readable (vm + 82) 1) (marked : readLE m (vm + 82) 1 = 1)
    (at₁ : readLE m (sp + 104) 8 = data) (at₂ : readLE m (sp + 112) 8 = len)
    (at₃ : readLE m (sp + 120) 8 = cap) (some : len ≠ 0) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64PushOnlyBase ∧ t.regs 1 = btcdRV64BuildWitnessProgramBase + 204 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = data ∧ t.regs 11 = len ∧
      t.regs 12 = cap ∧ t.mem = m) := by
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [recv]
  refine ⟨marker, ?_⟩
  rw [marked, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, at₂]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (bne_iff_ne.mpr some)]
  rv_block mapped
  rw [stack, at₁, at₃]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- For an empty input script, the function finds no program. -/
theorem skipPushOnly
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (no : r 10 = 0) (recv : readLE m (sp + 96) 8 = vm)
    (marker : DataAccess p.readable (vm + 82) 1) (marked : readLE m (vm + 82) 1 = 1)
    (at₂ : readLE m (sp + 112) 8 = 0) (witness : readLE m (sp + 152) 1 = bit) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 90, r, m⟩ (fun t =>
      t.pc = ending bit ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [recv]
  refine ⟨marker, ?_⟩
  rw [marked, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, at₂]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  iterate 5 rv_block mapped
  rw [stack, witness]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, ?_, stack, rfl,
    rfl⟩
  dsimp only
  simp only [beq_iff_eq]
  rfl

/-- For a push-only input script, the function calls `finalOpcodeData`. -/
theorem callFinal
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (yes : r 10 = 1)
    (at₁ : readLE m (sp + 104) 8 = data) (at₂ : readLE m (sp + 112) 8 = len)
    (at₃ : readLE m (sp + 120) 8 = cap) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 204, r, m⟩ (fun t =>
      t.pc = btcdRV64FinalOpcodeDataBase ∧ t.regs 1 = btcdRV64BuildWitnessProgramBase + 244 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = data ∧ t.regs 12 = len ∧
      t.regs 13 = cap ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, at₂, yes]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, at₁, at₃]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The words of the last push in the frame of the function. -/
def heldData (m : Memory) (sp ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 56) ptr) (sp + 40) len) (sp + 48) cap

/-- If the last push is empty, there is no program. -/
theorem emptyData
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (write : Span p.writable sp 153) (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (none : r 11 = 0) (witness : readLE m (sp + 152) 1 = bit) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 244, r, m⟩ (fun t =>
      t.pc = ending bit ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = heldData m sp (r 10) 0 (r 12)) := by
  have initial : Framed m m sp 153 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [stack, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
  rename_i live done
  rw [none] at live done ⊢
  rw [ite_eq_right (by decide)]
  iterate 3 rv_block live
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 2 rv_block live
  have kept : readLE (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 56) (r 10)) (sp + 40) 0) (sp + 48)
      (r 12)) (sp + 152) 1 = bit := by
    simp (disch := decide) only [DisjointRead.read_field, witness]
  rw [stack, kept]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, ?_, stack, rfl,
    rfl⟩
  dsimp only
  simp only [beq_iff_eq]
  rfl

/-- The function tests a last push that is not empty for a witness program. -/
theorem testData
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (some : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 244, r, m⟩ (fun t =>
      t.pc = btcdRV64IsWitnessProgramBase ∧ t.regs 1 = btcdRV64BuildWitnessProgramBase + 264 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧
      t.regs 12 = r 12 ∧ t.mem = heldData m sp (r 10) (r 11) (r 12)) := by
  have initial : Framed m m sp 153 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [stack, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
  rename_i live done
  rw [ite_eq_left (bne_iff_ne.mpr some)]
  rv_block live
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- If the redeem script is no witness program, the search ends. -/
theorem noProgram
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (no : r 10 = 0) (witness : readLE m (sp + 152) 1 = bit) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 264, r, m⟩ (fun t =>
      t.pc = ending bit ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [stack, no]
  iterate 3 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  iterate 2 rv_block mapped
  rw [stack, witness]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), _, .refl, ?_, stack, rfl,
    rfl⟩
  dsimp only
  simp only [beq_iff_eq]
  rfl

end BtcLean.Impl.ISA.RV64.BuildWitness
