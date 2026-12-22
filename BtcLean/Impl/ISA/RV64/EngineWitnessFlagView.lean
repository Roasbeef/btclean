import BtcLean.Impl.ISA.RV64.EngineWitnessFlagReturn
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierTransaction
import BtcLean.Impl.ISA.Spend.ConstructorView

/-!
  # RV64 constructor field readbacks

  NewEngine writes the low 32 bits of x15 before calling its
  parsers. At the public return the engine still holds the whole
  consensus argument and the transaction header from x13.

  Checked claims:
  * The engine at the returned pointer retains the selected input
    index and both nil program pointers.
  * The public return restores the stack, thread and return PC.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE State DisjointRead)
open Tokenizer (word)
open RV64.NewEngine RV64.Execute Spend

set_option maxRecDepth 65536

variable {i : Nat} {sig pk : List UInt8} {m : Memory} {flags : Script.Flags} {out : State}

private theorem completedFields (m : Memory) (vm pair script len cap : Word)
    (r : Nat → Word) (main alt : Word) :
    let model := completed m vm pair script len cap r main alt
    readLE model (vm + 0) 4 = ((r 15).truncate 32).zeroExtend 64 ∧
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
engine in x10 and the nil error in x11 and x12. The original live
regions remain unchanged outside the constructor frame. -/
theorem Constructed.observed (ret : Constructed m flags i sig pk out) :
    out.pc = 0x5000 ∧ out.regs 2 = 0x8000 ∧ out.regs 27 = 0x6000 ∧
    out.regs 10 = window 0 ∧ out.regs 10 ≠ 0 ∧ out.regs 11 = 0 ∧ out.regs 12 = 0 ∧
    Core.Heap.Preserved live old 296 m out.mem := by
  obtain ⟨_, _, _, _, success⟩ := ret
  have frame := returnedFrame success
  obtain ⟨pc, sp, g, vm, ne, err, data, _⟩ := success
  exact ⟨pc, sp, g, vm, vm ▸ ne, err, data, frame.kept⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
