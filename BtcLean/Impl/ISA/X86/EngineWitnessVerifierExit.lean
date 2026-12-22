import BtcLean.Impl.ISA.X86.EngineWitnessRecordResume

/-!
  # The parser returns to the linked x86-64 constructor

  Checked claims:
  * The live argument slots and selected branch suffice for a checked
    return with the exact verifier fields or the original error.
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


/-- The constructor resumes after its call with the same scratch
choices, selected arguments and error tag. -/
structure VerifierRecord (out y b : State) : Prop where
  /-- The final checked transfer is the parser's RET. -/
  ret : Returns permissions y (· = b)
  /-- The original call resumes at the saved link. -/
  pc : b.pc = btcdAMD64NewBaseSigVerifierBase + 143
  /-- The caller regains its stack and frame pointers. -/
  stack : b.regs 4 = parserFrame + 80 ∧ b.regs 5 = parserFrame + 472
  /-- The goroutine, thread base and XMM15 retain their expected values. -/
  abi : b.regs 14 = 0x6000 ∧ b.fsBase = out.fsBase ∧ b.regs 46 = 0 ∧ b.regs 47 = 0
  /-- On success both words are nil. Otherwise the parser forwards its error. -/
  error : b.regs 0 = y.regs 3 ∧ b.regs 3 = if y.regs 3 = 0 then 0 else y.regs 1
  /-- Both branches first clear all 112 bytes, including the padding. -/
  mem : b.mem = recordResult y.mem parserFrame y.regs (decide (y.regs 3 = 0))
  /-- All fields of the successful verifier refer to actual arguments. -/
  fields : b.regs 0 = 0 → VerifierFields out b.mem (b.regs 4) (y.regs 0)

/-- The measured frame, original link and checked result branch
together supply the two possible linked returns. -/
theorem VerifierSelected.returnsWith {start : State}
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (path : ParserPath v out) (engine : out.regs 9 = window 0)
    (base : BaseCall permissions checkFrame (window 0) start v)
    (code : Loaded live old y.mem btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier
      (UserSpan permissions.executable btcdAMD64ParseBaseSigVerifierBase
        btcdAMD64ParseBaseSigVerifier.size)) :
    ∃ b, VerifierRecord out y b := by
  obtain ⟨b, ret, pc, stack, bp, g, tls, lo, hi, heap, pair⟩ :=
    choice.resumeWith run path base code
  refine ⟨b, ret, pc, ⟨stack, bp⟩, ⟨g, tls, lo, hi⟩, pair, heap, ?_⟩
  intro ok
  have nil := pair.1.symm.trans ok
  have equal := heap.trans
    (congrArg (recordResult y.mem parserFrame y.regs) (decide_eq_true nil))
  exact Eq.mpr (congrArg₂ (fun m addr => VerifierFields out m addr (y.regs 0))
    equal stack) (choice.fieldsWith run path engine nil)

/-- The original clear-flag entry reaches the verifier record return. -/
theorem VerifierSelected.returns (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    ∃ b, VerifierRecord out y b := by
  obtain ⟨_, _, base⟩ := entry.context.call.path
  exact choice.returnsWith run entry.path entry.engine base (choice.loaded run entry)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
