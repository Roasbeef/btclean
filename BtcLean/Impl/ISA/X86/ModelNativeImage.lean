import BtcLean.Impl.ISA.X86.LoopModelImage
import BtcLean.Impl.ISA.X86.LoopProgramJob
import BtcLean.Impl.ISA.X86.ModelHash
import BtcLean.Impl.ISA.X86.ModelNative

/-!
  # The example memory holds the code for witness programs on x86-64

  Checked claims:
  * The example memory holds the code and the constants of the loop, of the BIP143 signature
    hash and of verifyWitnessProgram, also after it gets the witness and the engine.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.Loop
open BtcLean.Serialize

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {E : Nat → Word}

/-- Every function of the witness signature hash is in the example. -/
private theorem witness_sub : ∀ t ∈ witnessCodes, t ∈ code := by
  unfold witnessCodes SegwitHash.texts SegwitOutput.texts HashDriver.texts OpCheckSig.witnessTexts
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
    false_imp_iff, implies_true, and_true]
  simp only [code, OpCheckSig.texts, HashDriver.texts, Wire.texts, Wire.lendTexts, Wire.tagTexts,
    engine, native, List.mem_append, List.mem_cons, true_or, or_true, and_true]

/-- Every function of verifyWitnessProgram is in the example. -/
private theorem program_sub : ∀ t ∈ programCodes, t ∈ code := by
  unfold programCodes
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [code, OpCheckSig.texts, HashDriver.texts, engine, hashing, native, KeyHash.here,
    List.mem_append, List.mem_cons, true_or, or_true, and_true]

/-- The example memory holds the code of the witness signature hash. -/
theorem witness_image_root (l : Fits body i input sig pk) :
    WitnessImage permissions Rooted (start body i input sig pk) where
  codes t mem := linked_root l (witness_sub t mem)
  tables t mem := constant_root l (by simp only [data, List.mem_append, mem, true_or, or_true])
  types k := constant_root l (by
    cases k <;> simp [data, constants, descriptors, keyConstants, HashDriver.constants,
      OpCheckSig.tables, Wire.tagTables])

/-- The example memory holds the code of verifyWitnessProgram. -/
theorem program_image_root (l : Fits body i input sig pk) :
    ProgramImage permissions Rooted (start body i input sig pk) where
  codes t mem := linked_root l (program_sub t mem)
  header := constant_root l (by simp [data, descriptors])
  byte := constant_root l (t := (GoElement.byte.base, GoElement.byte.image))
    (by simp [data, OpCheckSig.tables])

/-- All code and all constants are still in the memory with the witness and the engine. -/
theorem native_images (l : Fits body i input sig pk) (r : Room ledge items) :
    LoopImage permissions granted (ground E (laden body i input pk items sig)) ∧
      PayToHash.Image permissions granted (ground E (laden body i input pk items sig)) ∧
        WitnessImage permissions granted (ground E (laden body i input pk items sig)) ∧
          ProgramImage permissions granted (ground E (laden body i input pk items sig)) :=
  have same : ∀ x, Rooted x → _ := fun _ h => rooted_native (E := E) r h
  ⟨(loop_image_root l).steady same, (first_image_root l).steady same,
    (witness_image_root l).steady same, (program_image_root l).steady same⟩

end BtcLean.Impl.ISA.X86.Model
