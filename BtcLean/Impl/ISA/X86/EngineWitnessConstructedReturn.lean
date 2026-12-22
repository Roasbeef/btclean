import BtcLean.Impl.ISA.X86.EngineWitnessVerifierRecord
import BtcLean.Impl.ISA.X86.ExecuteConstructorReturn

/-!
  # The x86-64 CHECKSIG verifier constructor returns

  Checked claims:
  * Both arms return to the same measured caller at +2010.
  * The interface tag and data survive the two local copies, output
    writes and return through the actual link.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d : State}

/-- The base of the constructor frame after the nested parser returns. -/
def constructorSP : Word := parserFrame + 80

/-- The checked return to CHECKSIG, including the measured branch result. -/
structure Constructed (b d : State) : Prop where
  /-- The constructor ends at a checked RET. -/
  ret : Returns permissions b (· = d)
  /-- The measured return link resumes CHECKSIG. -/
  pc : d.pc = btcdAMD64OpcodeCheckSigBase + 2010
  /-- The nil test selects the writes to the caller's object. -/
  mem : d.mem = constructorResult b.mem constructorSP (decide (b.regs 0 = 0))
  /-- The caller regains the 288-byte output and its saved base pointer. -/
  stack : d.regs 4 = checkFrame + 296 ∧ d.regs 5 = readLE b.mem (constructorSP + 392) 8
  /-- The goroutine, thread base and XMM15 retain their expected values. -/
  abi : d.regs 14 = 0x6000 ∧ d.fsBase = b.fsBase ∧ d.regs 46 = 0 ∧ d.regs 47 = 0
  /-- The parser's error interface is returned intact. -/
  error : d.regs 0 = b.regs 0 ∧ d.regs 3 = b.regs 3

/-- The same parser return feeds the actual constructor writes and RET. -/
theorem VerifierRecord.constructWith (back : VerifierRecord out y b)
    (ret : readLE y.mem (parserFrame + 480) 8 = btcdAMD64OpcodeCheckSigBase + 2010)
    (code : Loaded live old b.mem btcdAMD64NewBaseSigVerifierBase btcdAMD64NewBaseSigVerifier
      (UserSpan permissions.executable btcdAMD64NewBaseSigVerifierBase
        btcdAMD64NewBaseSigVerifier.size)) :
    ∃ d, Constructed b d := by
  have link : readLE b.mem (constructorSP + 400) 8 = btcdAMD64OpcodeCheckSigBase + 2010 :=
    (back.frame _ _ (separate (by decide) (by decide) (by decide))).trans ret
  obtain ⟨d, path, pc, heap, stack, frame, g, base, low, high, pair⟩ :=
    constructorReturn (s := b) (sp := constructorSP) (p := permissions) code.1 code.2.1
      back.pc back.stack.1 (readable (by decide)) (writable (by decide) (by decide))
      back.abi.2.2.1 back.abi.2.2.2 link
      (fun nil => back.error.2.trans (ite_eq_left (back.error.1.symm.trans nil)))
  exact ⟨d, path, pc, heap, ⟨stack, frame⟩, ⟨g.trans back.abi.1, base, low, high⟩, pair⟩

/-- The original parser entry retains the CHECKSIG link and loaded
constructor through the record writes. -/
theorem VerifierRecord.construct (back : VerifierRecord out y b)
    (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out) :
    ∃ d, Constructed b d := by
  obtain ⟨_, _, _, ret, _⟩ := choice.caller run entry
  exact back.constructWith ret
    (entry.context.call.loaded.base.after (entry.path.kept.trans (back.kept choice run)))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
