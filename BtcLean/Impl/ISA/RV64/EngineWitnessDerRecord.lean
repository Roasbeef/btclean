import BtcLean.Impl.ISA.RV64.EngineWitnessDerParser
import BtcLean.Impl.ISA.RV64.ExecuteDerRecord
import BtcLean.Impl.ISA.RV64.EngineWitnessRecordFrame

/-!
  # The RV64 rejected verifier record under DERSIG

  The outer parser's branch depends on the actual returned interface.
  It clears the verifier record without entering script selection.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * The original constructor receives the script-error pair unchanged.
  * The 112-byte record clear preserves the boxed error and the links.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m : Memory} {a s t u v z : State} {flags : Script.Flags}

open TokenizerImages
open Scan (Framed)

variable {fault : DerFailure} {c back y w b : State} {scratch : Memory}

/-- The enclosing parser returns a cleared verifier record and the
concrete script error at the constructor's actual continuation. -/
structure DerRecord (w b : State) : Prop where
  /-- The return follows the previous byte parser's checked RET. -/
  ret : Returns permissions w (· = b)
  /-- The constructor resumes at its saved link. -/
  pc : b.pc = btcdRV64NewBaseSigVerifierBase + 132
  /-- The stack again belongs to the constructor. -/
  stack : b.regs 2 = verifierSP
  /-- The same goroutine remains active. -/
  thread : b.regs 27 = 0x6000
  /-- The enclosing parser clears all fourteen local record words. -/
  memory : b.mem = clearReceiver w.mem parserSP 14
  /-- The interface still denotes the boxed script error. -/
  pair : b.regs 22 = btcdRV64ErrorITabBase ∧ b.regs 23 = window 5

/-- The outer parser writes only its fourteen local record words. -/
theorem DerRecord.frame (record : DerRecord w b) :
    Framed w.mem b.mem (parserSP + 64) 112 := by
  rw [record.memory]
  exact parserClear_framed _ _ 14 (by decide)

/-- The earlier caller's live memory is unchanged by the record clear. -/
theorem DerRecord.kept (record : DerRecord w b) :
    Core.Heap.Preserved live old 296 w.mem b.mem :=
  fun _ _ held gap => record.frame _ _ (outside (by decide) (by decide) held gap)

/-- The nonnil parser result reaches the verifier constructor
with the same script error and saved link. -/
theorem DerParsed.recordWithFrame (parsed : DerParsed t y w)
    (result : DerReturned fault scratch u z c back y)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : SignatureParserFrame m flags i signature s t) :
    ∃ b, DerRecord w b := by
  have code := (entry.code (base := btcdRV64ParseBaseSigVerifierBase)
    (bytes := btcdRV64ParseBaseSigVerifier) 6 rfl).after result.kept
  rw [← parsed.memory] at code
  have frame := result.frame
  rw [← parsed.memory] at frame
  have saved : readLE w.mem parserSP 8 = btcdRV64NewBaseSigVerifierBase + 132 :=
    (frame parserSP 8
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))).trans
      (entry.call.saved.2.1.trans parser.path.links.2.1)
  obtain ⟨x, branch, next, regs, mem⟩ :=
    derSelect (r := w.regs) code.1 code.2.1 parsed.result.2.1
  rw [← parsed.pc] at branch
  have gap := outside (b := parserSP) (k := 240) (by decide) (by decide)
    code.2.2.1 code.2.2.2
  obtain ⟨v, path, pc, cleared, rest⟩ :=
    clearRecord code.1 code.2.1 gap (writable (by decide) (by decide))
      (by decide) parsed.stack false
  rw [← regs, ← mem] at path
  change x.pc = btcdRV64ParseBaseSigVerifierBase + 356 at next
  simp only [Bool.false_eq_true, ↓reduceIte] at path pc rest
  rw [← next] at path
  have blank : Framed w.mem v.mem (parserSP + 64) 112 := by
    rw [cleared]
    exact parserClear_framed _ _ 14 (by decide)
  have clean := code.after (recordKept blank)
  have link := (blank _ _ (separate (by decide) (by decide) (by decide))).trans saved
  have zero := clearRecord_word w.mem parserSP
  rw [← cleared] at zero
  have done := derRecord clean.1 clean.2.1 (readable (by decide)) (by decide)
    (by decide) link ((rest 2 (by decide)).trans parsed.stack) zero
  rw [← pc] at done
  obtain ⟨pre, b, trace, op, step, addr, top, thread, same, _, tag, obj⟩ := done
  exact ⟨b, ⟨pre, b, (branch.trans path).trans trace, op, step, rfl⟩, addr, top,
    thread.trans ((rest 27 (by decide)).trans parsed.thread), same.trans cleared,
    tag.trans ((rest 11 (by decide)).trans parsed.result.2.1),
    obj.trans ((rest 12 (by decide)).trans parsed.result.2.2)⟩

/-- The checked non-nil branch returns the script-error pair to the
original constructor through its saved return address. -/
theorem DerParsed.record (parsed : DerParsed t y w)
    (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t) :
    ∃ b, DerRecord w b :=
  parsed.recordWithFrame result entry.signatureFrame parser.signatureFrame

/-- The constructor still sees the original converted error object. -/
theorem DerRecord.fields (record : DerRecord w b) (parsed : DerParsed t y w)
    (result : DerReturned fault scratch u z c back y) :
    ErrorAt b.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2 := by
  have data := result.fields
  rw [← parsed.memory] at data
  exact data.after record.frame (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
