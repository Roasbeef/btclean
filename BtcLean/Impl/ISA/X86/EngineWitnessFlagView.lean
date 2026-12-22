import BtcLean.Impl.ISA.X86.EngineWitnessFlagReturn
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierTransaction
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierWords
import BtcLean.Impl.ISA.Spend.ConstructorView

/-!
  # x86-64 constructor field readbacks

  NewEngine writes the low 32 bits of R8 before calling its
  parsers. At the public return the engine still holds the whole
  consensus argument and the transaction header from DI.

  Checked claims:
  * The engine at the returned pointer retains the selected input
    index and both nil program pointers.
  * The public return restores the stack, thread and return PC.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open RV64.EngineWitness (Segment window old live)
open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open Tokenizer (word)
open X86.NewEngine X86.Execute Spend

set_option maxRecDepth 65536

variable {i : Nat} {sig pk : List UInt8} {m : Memory} {flags : Script.Flags} {out : State}

private theorem completedFields (m : Memory) (vm pair script len cap : Word)
    (r : Nat → Word) (main alt : Word) :
    let model := completed m vm pair script len cap r main alt
    readLE model (vm + 0) 4 = ((r 8).truncate 32).zeroExtend 64 ∧
    readLE model (vm + 424) 8 = 0 := by
  simp (disch := decide) only [completed, txCopy, List.foldl_cons, List.foldl_nil,
    tokenModel, tokenizer, tokenFields, DisjointRead.read_field]
  refine ⟨by simpa using stacksModel_flags vm pair len r main alt, ?_⟩
  simp (disch := decide) only [stacksModel, mainModel, stackStores, scriptsModel,
    DisjointRead.read_field]
  unfold assigned
  split <;> simp (disch := decide) only [fields, DisjointRead.read_field]
  all_goals simp [readLE]

/-- The actual object holds all consensus bits, the selected index
and eight copied header words, with neither execution context set. -/
theorem Constructed.view (ret : Constructed m flags i sig pk out) :
    ConstructorView m out.mem flags i := by
  obtain ⟨_, _, _, _, success⟩ := ret
  have bytes := (returnedFrame success).bytes
  refine ⟨(bytes.read 0 4 (by decide)).trans
    ((completedFields ..).1.trans (btcdFlagArgument_stored flags)), success.input.1, ?_,
    (bytes.read 392 8 (by decide)).trans (completed_noWitness ..),
    (bytes.read 424 8 (by decide)).trans (completedFields ..).2⟩
  intro j hj
  rw [BitVec.add_assoc]
  exact (bytes.read _ 8 (by interval_cases j <;> decide)).trans
    (KeyHash.completedWord m _ _ _ _ _ (registers flags i pk) _ _ j hj)

/-- The fetched return restores the caller and exposes the nonnil
engine in AX and the nil error in BX and CX. The original live
regions remain unchanged outside the constructor frame. -/
theorem Constructed.observed (ret : Constructed m flags i sig pk out)
    {count : Nat}
    (ok : Segment.Installed m (SplitFixture.parts i count sig pk SequenceWit.images)) :
    out.pc = 0x5000 ∧ out.regs 4 = 0x8008 ∧ out.regs 5 = 0x7318 ∧
    out.regs 14 = 0x6000 ∧ out.fsBase = 0 ∧ out.regs 46 = 0 ∧ out.regs 47 = 0 ∧
    out.regs 0 = window 0 ∧ out.regs 0 ≠ 0 ∧ out.regs 3 = 0 ∧ out.regs 1 = 0 ∧
    Core.Heap.Preserved live old 296 m out.mem := by
  obtain ⟨_, _, _, _, success⟩ := ret
  have frame := returnedFrame success
  obtain ⟨pc, sp, bp, g, fs, lo, hi, vm, ne, err, data, _⟩ := success
  have link : readLE m (registers flags i pk 4) 8 = 0x5000 := ok.readField (i := 7) rfl
  exact ⟨pc.trans link, sp, bp, g, fs, lo, hi, vm, vm ▸ ne, err, data, frame.kept⟩

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
