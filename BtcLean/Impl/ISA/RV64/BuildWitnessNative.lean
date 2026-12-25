import BtcLean.Impl.ISA.RV64.BuildWitnessEntry
import BtcLean.Impl.ISA.RV64.ProgramFound

/-!
  # The RV64 witness helper on a native witness program

  With an empty unlocking script and a locking script that is a witness program,
  buildWitnessProgram stores the version and the program in the engine and
  returns a nil error. It does not use the witness.

  Checked claims:
  * The helper reads the locking script twice, once to test it and once to take
    it apart.
  * The engine then holds the version and the program, which is a part of the
    locking script.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data cap ra : Word}
  {bytes program : List UInt8} {ver : Nat} {present : Bool}

/-- The prologue also saves the length of the unlocking script and the locking
slice. -/
theorem callTestSlots (present : Bool)
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 88) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (witness : r 17 = if present then 1 else 0) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase, r, m⟩ (fun s =>
      AtTestWith present m sp r s ∧ readLE s.mem (sp + 112) 8 = r 12 ∧
      readLE s.mem (sp + 128) 8 = r 14 ∧ readLE s.mem (sp + 136) 8 = r 15 ∧
      readLE s.mem (sp + 144) 8 = r 16) := by
  have initial : Framed m m sp 153 := fun _ _ _ => rfl
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceNeg, store64]
  iterate 2
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
    simp (config := { failIfUnchanged := false }) only [stack, BitVec.add_assoc,
      BitVec.reduceAdd, BitVec.reduceNeg, store64]
  iterate 8
    simp (config := { failIfUnchanged := false }) only [BitVec.reduceAdd, store64, witness]
    refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
    rv_witness_store mapped safe
  rename_i final done
  refine ⟨_, .refl, ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, done, ?_⟩, ?_⟩
  · simp [put_apply, BitVec.reduceAdd]
  · dsimp only
    have atBase (out : Memory) : readLE out sp 8 = readLE out (sp + 0) 8 := by simp
    rw [atBase]
    simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field,
      Scan.read_eight, true_and]
    cases present <;> simp [readByte, storeLE]
  · dsimp only
    simp (disch := decide) only [BitVec.ofNat_eq_ofNat, DisjointRead.read_field,
      Scan.read_eight, and_self]

/-- After a positive test with an empty unlocking script, the helper takes the
locking script apart. -/
theorem callExtract
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (yes : r 10 = 1) (empty : readLE m (sp + 112) 8 = 0) (nonnull : data ≠ 0)
    (ptr : readLE m (sp + 128) 8 = data) (len : readLE m (sp + 136) 8 = word bytes.length)
    (room : readLE m (sp + 144) 8 = cap) :
    CheckedArrives p ⟨btcdRV64BuildWitnessProgramBase + 90, r, m⟩ (fun s =>
      s.pc = btcdRV64ExtractWitnessProgramInfoBase ∧
      s.regs 1 = btcdRV64BuildWitnessProgramBase + 498 ∧ s.regs 2 = sp ∧ s.regs 27 = r 27 ∧
      s.regs 10 = data ∧ s.regs 11 = word bytes.length ∧ s.regs 12 = cap ∧ s.mem = m) := by
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64BuildWitnessProgramBase
      btcdRV64BuildWitnessProgram.size) := Need.some.mpr ex
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, empty]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_block mapped
  simp only [stack, ptr, len, room]
  iterate 4 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [ite_eq_left (bne_iff_ne.mpr nonnull)]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩

/-- The engine after the helper stored a program. The arguments are the version
and the slice header of the program. -/
def stored (m : Memory) (vm ver ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 384) ver) (vm + 400) len) (vm + 408) cap)
    (vm + 392) ptr

/-- The helper stores the program in the engine and returns a nil error. -/
theorem storeProgram
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead vm 440 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (read : Span p.readable sp 153) (aligned : sp.toNat % 8 = 0) (stack : r 2 = sp)
    (write : Span p.writable vm 440) (lined : vm.toNat % 8 = 0)
    (recv : readLE m (sp + 96) 8 = vm) (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (apart : DisjointRead vm 440 sp 8) (nil : r 14 = 0 ∧ r 15 = 0)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead vm 440 btcdRV64Barrier 4) :
    RunToRet (some p) ⟨btcdRV64BuildWitnessProgramBase + 498, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 88 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧ t.regs 11 = 0 ∧
      t.mem = stored m vm (r 10) (r 11) (r 12) (r 13)) := by
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64BuildWitnessProgramBase
      btcdRV64BuildWitnessProgram.size) := Need.some.mpr ex
  have slot {off : Word} (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.writable (vm + off) 8 := Spend.rvSlot write lined fits (by decide) even
  have start : Framed m m vm 440 := fun _ _ _ => rfl
  rv_block mapped
  simp only [stack, recv, store64]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    slot (by decide) (by decide), ?_⟩
  have one : Framed m (storeLE 8 m (vm + 384) (r 10)) vm 440 := start.write (by decide)
  have code1 := one.mapped safe mapped
  rv_block code1
  refine ⟨slot (by decide) (by decide), ?_⟩
  have two : Framed m (storeLE 8 (storeLE 8 m (vm + 384) (r 10)) (vm + 400) (r 12)) vm 440 :=
    one.write (by decide)
  have code2 := two.mapped safe mapped
  rv_block code2
  refine ⟨slot (by decide) (by decide), ?_⟩
  have three : Framed m (storeLE 8 (storeLE 8 (storeLE 8 m (vm + 384) (r 10)) (vm + 400) (r 12))
    (vm + 408) (r 13)) vm 440 := two.write (by decide)
  have code3 := three.mapped safe mapped
  rv_block code3
  have place : btcdRV64BuildWitnessProgramBase + (512#64 + (8204288 + 1536)) =
      btcdRV64Barrier := rfl
  rw [place, three _ _ away, off, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  rv_block code3
  refine ⟨slot (by decide) (by decide), ?_⟩
  have four := three.write (off := 392) (v := r 11) (width := 8) (by decide)
  have code4 := four.mapped safe mapped
  rv_block code4
  rw [stack]
  refine ⟨?_, by rw [four _ _ apart, link, even], rfl, trivial, nil.1, nil.2, rfl⟩
  simpa using Spend.rvSlot (off := 0) read aligned (n := 8) (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.BuildWitness
