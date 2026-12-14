import BtcLean.Impl.ISA.RV64.BuildWitnessReach
import BtcLean.Impl.ISA.RV64.EngineResult

/-!
  # Unexpected witness data in the RV64 Go helper

  After a negative witness test the helper inspects the engine's
  script-hash marker. When it is clear, only the saved witness byte
  determines the result. A set byte selects ErrWitnessUnexpected.

  Checked claims:
  * A non-script-hash engine branches on the saved witness byte.
    A set byte reaches error construction at offset 418.
  * The linked stores and trampoline pass code 63 and the linked
    string pointer and length to runtime.convT.
  * The epilogue returns the error interface to the original caller.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

/-- A clear script-hash marker leaves the saved presence byte to
select the nil return or the unexpected witness error. -/
theorem witnessBranch {bit : Word}
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (no : r 10 = 0) (receiver : readLE m (sp + 96) 8 = vm)
    (marker : DataAccess p.readable (vm + 82) 1) (plain : readLE m (vm + 82) 1 = 0)
    (witness : readLE m (sp + 152) 1 = bit) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 90, r, m⟩ (fun t =>
      t.pc = (if bit = 0 then btcdRV64BuildWitnessProgramBase + 474
        else btcdRV64BuildWitnessProgramBase + 418) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.mem = m) := by
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [receiver]
  refine ⟨marker, ?_⟩
  rw [plain, ite_eq_left (by decide)]
  rv_block mapped
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [witness]
  refine ⟨_, .refl, ?_, stack, rfl, rfl⟩
  dsimp only
  simp only [beq_iff_eq]
  rfl

/-- The failed witness test, clear engine marker and set witness
byte lead to error construction without touching memory. -/
theorem unexpected (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (no : r 10 = 0) (receiver : readLE m (sp + 96) 8 = vm)
    (marker : DataAccess p.readable (vm + 82) 1) (plain : readLE m (vm + 82) 1 = 0)
    (witness : readLE m (sp + 152) 1 = 1) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 90, r, m⟩ (fun t =>
      t.pc = btcdRV64BuildWitnessProgramBase + 418 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = m) := by
  simpa using witnessBranch mapped ex read aligned stack no receiver marker plain witness

/-- The error stores and trampoline call the linked conversion
helper with code 63 and its message descriptor. The helper's saved
link and the constructor's older link both survive these stores. -/
theorem requestBox (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (jump : Mapped btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline m)
    (jumpEx : TextAccess p btcdRV64ConvTTrampolineBase btcdRV64ConvTTrampoline.size)
    (jumpSafe : DisjointRead sp 153 btcdRV64ConvTTrampolineBase
      btcdRV64ConvTTrampoline.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 418, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTBase ∧ t.regs 1 = btcdRV64BuildWitnessProgramBase + 454 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = errorType btcdRV64ErrorITab ∧
      t.regs 11 = sp + 64 ∧ Framed m t.mem sp 153 ∧ readLE t.mem sp 8 = readLE m sp 8 ∧
      readLE t.mem (sp + 88) 8 = readLE m (sp + 88) 8 ∧
      Spend.ErrorAt t.mem (sp + 64) 63 0x5aa906 40) := by
  have initial : Framed m m sp 153 := fun _ _ _ => rfl
  rv_block mapped
  iterate 3
    simp (config := { failIfUnchanged := false }) only [stack, store64]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
  rename_i final done
  have linked := done.mapped jumpSafe jump
  change CheckedArrives p ⟨btcdRV64ConvTTrampolineBase, _, _⟩ _
  rv_block linked
  refine ⟨_, .refl, rfl, rfl, stack, rfl, rfl, ?_, done, ?_⟩
  · simp [put_apply, stack]
  dsimp only
  have atBase (out : Memory) : readLE out sp 8 = readLE out (sp + 0) 8 := by simp
  rw [atBase, atBase m]
  simp (disch := decide) only [Spend.ErrorAt, BitVec.add_assoc, BitVec.ofNat_eq_ofNat,
    BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight, true_and]
  decide

/-- The helper returns the linked table and converted data through
its original caller link, leaving memory and the Go thread intact. -/
theorem leave (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (stack : r 2 = sp) (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64BuildWitnessProgramBase + 454, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.mem = m ∧
      t.regs 10 = btcdRV64ErrorITabBase ∧ t.regs 11 = r 10) := by
  have ex₁ : Need (some p)
      (fun p => TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [stack, saved]
  exact ⟨link, even, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.BuildWitness
