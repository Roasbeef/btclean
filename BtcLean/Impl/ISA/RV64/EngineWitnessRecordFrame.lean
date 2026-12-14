import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierSelected
import BtcLean.Impl.ISA.RV64.ExecuteRecordFill
import BtcLean.Impl.ISA.RV64.ExecuteRecordReturn

/-!
  # The enclosing RV64 parser's local verifier record

  Checked claims:
  * The returned record writes affect only its 112 local bytes.
    The saved arguments and surrounding caller links stay intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

/-- The enclosing parser clears one local record, filling its
fields only when the inner parser returned a nil error. -/
def recordOutput (m : Memory) (args : Nat → Word) (hashType : Word) (ok : Bool) : Memory :=
  let blank := clearReceiver m parserSP 14
  if ok then recordStore blank parserSP args hashType else blank

/-- The combined writes to the verifier record affect exactly one
local region, disjoint from the two surrounding caller links. -/
theorem recordOutput_framed (m : Memory) (args : Nat → Word) (hashType : Word) (ok : Bool) :
    Framed m (recordOutput m args hashType ok) (parserSP + 64) 112 := by
  have blank := parserClear_framed m parserSP 14 (by decide)
  cases ok
  · exact blank
  intro x n away
  exact (recordStore_framed _ _ _ _ x n away).trans (blank _ _ away)

/-- Record writes leave all protected client data and code unchanged. -/
theorem recordKept (frame : Framed m heap (parserSP + 64) 112) :
    Core.Heap.Preserved live old 296 m heap :=
  fun _ _ span gap => frame _ _ (outside (by decide) (by decide) span gap)

/-- The argument spills are in the previous caller's frame, above
the entire verifier record. -/
theorem recordSaved (frame : Framed m heap (parserSP + 64) 112)
    (saved : ParserSaved m parserSP t.regs) : ParserSaved heap parserSP t.regs := by
  unfold Framed at frame
  simp (disch := exact DisjointRead.atOffsets _ (by decide)) only [ParserSaved, frame]
  exact saved

/-- The parser returns the actual argument fields or an empty record
and uses the original interface tag to select between these results. -/
def VerifierRecord (t w y b : State) : Prop :=
  let ok := decide (w.regs 11 = 0)
  Returns permissions y (· = b) ∧
  RecordBack (recordOutput y.mem t.regs (w.regs 10) ok) parserSP (y.regs 27)
    t.regs (w.regs 10) ok b

variable {y b : State}

/-- Both returns leave all reads outside the local record unchanged. -/
theorem VerifierRecord.frame (run : VerifierRecord t w y b) :
    Framed y.mem b.mem (parserSP + 64) 112 := by
  rw [run.2.2.2.2.1]
  exact recordOutput_framed _ _ _ _

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
