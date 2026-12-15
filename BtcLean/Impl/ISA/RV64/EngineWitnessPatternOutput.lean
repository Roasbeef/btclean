import BtcLean.Impl.ISA.RV64.EngineWitnessPatternSaved

/-!
  # Returning the measured signature encoding

  Checked claims:
  * A real linked return delivers the pointer, full length and
    capacity at the caller's +68 continuation.
  * The saved locking script and both links remain in memory.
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

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- The encoder's actual return provides the original caller words
and the entire serialized signature for the next linked call. -/
structure PatternOutput (j : State) (bytes : List UInt8) (y z : State) : Prop where
  /-- The saved link is reloaded by the checked epilogue. -/
  ret : Returns permissions y (· = z)
  /-- The return reaches removeSignature at its own continuation. -/
  pc : z.pc = btcdRV64RemoveSignatureBase + 68
  /-- The enclosing helper's stack and goroutine are restored. -/
  caller : z.regs 2 = patternEntrySP ∧ z.regs 27 = 0x6000
  /-- The complete slice occupies exactly its capacity. -/
  args : z.regs 10 = patternPtr ∧ z.regs 11 = word (Script.pushEncoding bytes).length ∧
    z.regs 12 = word (Script.pushEncoding bytes).length
  /-- No store follows the move. -/
  mem : z.mem = y.mem
  /-- The enclosing link points back into the base verifier. -/
  outer : readLE z.mem patternEntrySP 8 = btcdRV64BaseSigVerifierVerifyBase + 54
  /-- The locking script was set aside in the caller's argument slots. -/
  program : SliceAt z.mem (patternEntrySP + 64) 0x9000 25 25
  /-- The original program and linked code still agree with entry memory. -/
  kept : Core.Heap.Preserved live old 296 j.mem z.mem

/-- The move gives the encoder exactly the four saved words used to
return to removeSignature, with the script header still intact. -/
theorem PatternCopy.finish (copy : PatternCopy signature.data w y)
    (call : RemovalCall m h signature t x j) (start : PatternCall j k)
    (ask : PatternRequest signature.data k l)
    (alloc : PatternAllocation scratch signature.data l u)
    (fill : PatternFilled j signature.data u v) (move : PatternMove j signature.data v w) :
    ∃ z, PatternOutput j signature.data y z := by
  have kept := start.kept.trans (ask.kept.trans (alloc.kept.trans (fill.kept.trans
    (move.kept.trans (copy.kept move fill.limit)))))
  have code := (call.code 2 rfl).after kept
  obtain ⟨link, _, _, _, outer, program, _⟩ := ask.saved start call
  have here : readLE y.mem patternSP 8 = btcdRV64RemoveSignatureBase + 68 :=
    (copy.saved alloc fill move (by decide) (by decide)
      (separate (by decide) (by decide) (by decide))).trans link
  obtain ⟨ptr, len, cap⟩ := copy.words fill move
  obtain ⟨last, z, trace, decoded, step, pc, mem, top, thread, result, count, space⟩ :=
    patternReturn (r := y.regs) code.1 code.2.1 (readable (by decide)) (by decide)
      copy.caller.1 here ptr len cap
  rw [← copy.pc] at trace
  refine ⟨z, ⟨last, z, trace, decoded, step, rfl⟩, pc,
    ⟨top.trans (by decide), thread.trans copy.caller.2⟩, ⟨result, count, space⟩, mem, ?_,
    ⟨?_, ?_, ?_⟩, mem.symm ▸ kept⟩
  all_goals
    rw [mem, copy.saved alloc fill move]
    · first | exact outer | exact program.1 | exact program.2.1 | exact program.2.2
    · decide
    · decide
    · exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
