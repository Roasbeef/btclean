import BtcLean.Impl.ISA.X86.EngineWitnessRecordFields

/-!
  # The x86-64 parser's result branch

  Checked claims:
  * The live interface tag determines the selected block. The actual
    result buffer is writable and all saved inputs are readable.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 512

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b : State}


/-- The parser is at the block selected by its preserved interface tag. -/
theorem VerifierSelected.location (choice : VerifierSelected out w y) :
    y.pc = btcdAMD64ParseBaseSigVerifierBase +
      (if decide (y.regs 3 = 0) then 252 else 423) := by
  have arm := choice.arm
  by_cases nil : w.regs 3 = 0
  · rw [ite_eq_left nil] at arm
    rw [ite_eq_left (decide_eq_true (choice.values.2.trans nil))]
    exact arm.1
  rw [ite_eq_right nil] at arm
  rw [ite_eq_right (fun ok => nil (choice.values.2.symm.trans (of_decide_eq_true ok)))]
  exact arm.1

/-- The parser has permission to write its output and read the caller's
saved frame and arguments. -/
theorem resultAccess :
    UserSpan permissions.writable parserFrame 192 ∧
    UserSpan permissions.readable parserFrame 248 :=
  ⟨writable (by decide) (by decide), readable (by decide)⟩

/-- The parser's code is live through the selected block. -/
theorem VerifierSelected.loaded
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    Loaded live old y.mem btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier
      (UserSpan permissions.executable btcdAMD64ParseBaseSigVerifierBase
        btcdAMD64ParseBaseSigVerifier.size) := by
  obtain ⟨_, _, _, _, _, _, _, mem, _⟩ := run.regs
  rw [choice.mem, mem]
  exact (entry.code 4 rfl).after run.start.1.kept

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
