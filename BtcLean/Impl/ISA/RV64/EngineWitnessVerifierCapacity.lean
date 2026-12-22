import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierReturned
import BtcLean.Impl.ISA.Spend.SignatureSpace

/-!
  # Live caller words after the RV64 value parser

  Checked claims:
  * The measured capacity allows removal of the last hash-type byte.
  * The saved argument words, active script index and two enclosing
    links survive both parser error paths and the success path.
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

/-- The capacity of the first selected unlocking push accommodates
its prefix after the final hash-type byte is removed. -/
theorem ParserEntry.prefixFits (entry : ParserEntry m body i sig h signature key a s t)
    (unlock : PushSequence sig [signature, key]) :
    (t.regs 14 + -1).toNat ≤ (t.regs 15).toNat := by
  obtain ⟨_, _, _, _, _, _, _, capacity⟩ := entry.path.args
  rw [entry.sigBytes.lastOffset.1, capacity, entry.receiver.context.call.signatureWords.2.2]
  exact unlock.signaturePrefix

/-- The enclosing parser can still read the saved receiver and both
slices, its own return link and the constructor's link. -/
theorem ParseReturned.callerWith {bits : Word}
    (run : ParseReturned t u w method signature key bits)
    (path : ParserPath s t) :
    ParserSaved w.mem parserSP t.regs ∧
    readLE w.mem parserSP 8 = btcdRV64NewBaseSigVerifierBase + 132 ∧
    readLE w.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728 ∧
    readLE w.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 := by
  have frame := run.start.2.1
  unfold ParseFrame Framed at frame
  rw [run.regs.2.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := exact separate (by decide) (by decide) (by decide)) only [ParserSaved, frame]
    exact path.saved
  · exact run.start.1.saved.2.1.trans path.links.2.1
  · exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans path.links.2.2.1
  exact (frame _ _ (separate (by decide) (by decide) (by decide))).trans path.links.2.2.2

/-- The enclosing words are preserved in particular for clear flags. -/
theorem ParseReturned.caller (run : ParseReturned t u w method signature key)
    (path : ParserPath s t) :
    ParserSaved w.mem parserSP t.regs ∧
    readLE w.mem parserSP 8 = btcdRV64NewBaseSigVerifierBase + 132 ∧
    readLE w.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728 ∧
    readLE w.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760 :=
  run.callerWith path

/-- The selected script fields and current index belong to the same
engine at the outer parser continuation. -/
theorem ParseReturned.fixed (run : ParseReturned t u w method signature key)
    (entry : ParserEntry m body i sig h signature key a s t) :
    FromConstructor m i sig h w.mem ∧ readLE w.mem (window 0 + 152) 8 = 1 := by
  have frame := run.start.2.1
  rw [run.regs.2.2.2.1]
  constructor
  · exact entry.fixed.after (fun _ _ read => frame _ _
      (read.apart (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))))
  rw [← entry.engine]
  apply Eq.trans _ entry.current
  rw [entry.engine]
  exact frame _ _ (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
