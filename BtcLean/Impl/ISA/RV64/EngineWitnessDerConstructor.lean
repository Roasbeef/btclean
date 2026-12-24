import BtcLean.Impl.ISA.RV64.EngineWitnessDerRecord
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierBack

/-!
  # The RV64 return of the DER error to CHECKSIG

  The constructor handles the same tagged return used by its ordinary
  parser path. The only extra writable memory is the conversion box.

  Checked claims:
  * The reached signature frame suffices for either public key length.
  * The error and constructor return use the original saved links.
  * Both the boxed object and the higher opcode caller survive.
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

variable {fault : DerFailure} {c back y w b d : State} {scratch : Memory}

/-- The checked constructor return preserves the higher caller and
forwards precisely the boxed error created by the signature method. -/
structure DerConstructed (m : Memory) (fault : DerFailure) (t b d : State) : Prop where
  /-- These are the existing checked constructor writes and RET. -/
  built : KeyHash.Constructed b d
  /-- The opcode regains its goroutine. -/
  thread : d.regs 27 = 0x6000
  /-- The exact script-error pair is available in the opcode registers. -/
  pair : d.regs 10 = btcdRV64ErrorITabBase ∧ d.regs 11 = window 5
  /-- The destination holds the selected code and string header. -/
  fields : ErrorAt d.mem (window 5) (word fault.code) fault.message.1 fault.message.2.2
  /-- The original loaded code and data remain available. -/
  kept : Core.Heap.Preserved live old 296 m d.mem
  /-- The parser path and constructor write below the opcode's inputs. -/
  frame : DerFrame t.mem d.mem (verifierSP + 584)
  /-- The protected dispatch link stays in the gap before the caller output. -/
  dispatch : readLE d.mem checkSigSP 8 = btcdRV64DispatchOpcodeBase + 2760

/-- The verifier constructor forwards the parser's error through
the original opcode link and preserves the boxed fields. -/
theorem DerRecord.constructWithFrame (record : DerRecord w b)
    (parsed : DerParsed t y w) (result : DerReturned fault scratch u z c back y)
    (entry : SignatureEncodingFrame m flags i signature t u method)
    (parser : SignatureParserFrame m flags i signature s t) :
    ∃ d, DerConstructed m fault t b d := by
  have caller := result.callerWithFrame entry
  have first := result.kept
  rw [← parsed.memory] at caller first
  have changed := (entry.kept.trans first).trans record.kept
  have link : readLE b.mem verifierSP 8 = btcdRV64OpcodeCheckSigBase + 1728 := by
    rw [record.frame _ _ (separate (by decide) (by decide) (by decide)),
      caller _ _ (separate (by decide) (by decide) (by decide))
        (separate (by decide) (by decide) (by decide))]
    exact parser.path.links.2.2.1
  have frame : DerFrame t.mem b.mem (verifierSP + 584) :=
    (caller.extend (by decide)).trans (DerFrame.stack record.frame (by decide) (by decide))
  have data := record.fields parsed result
  have fn := (entry.code (base := btcdRV64NewBaseSigVerifierBase)
    (bytes := btcdRV64NewBaseSigVerifier) 7 rfl).after (first.trans record.kept)
  obtain ⟨v, blank⟩ := emptyOutput fn record.pc record.stack
  obtain ⟨d, built⟩ := blank.returns fn link (fun h =>
    ((by decide : btcdRV64ErrorITabBase ≠ 0) (record.pair.1.symm.trans h)).elim)
  obtain ⟨_, mem, _, thread, tag, obj⟩ := built.2
  have left := verifierLocal_framed b
  have right := verifierResult_framed b
  rw [← mem] at right
  have kept : Core.Heap.Preserved live old 296 b.mem d.mem :=
    fun _ _ held gap =>
      (right _ _ (outside (by decide) (by decide) held gap)).trans
        (left _ _ (outside (by decide) (by decide) held gap))
  refine ⟨d, built, thread.trans record.thread,
    ⟨tag.trans record.pair.1, obj.trans record.pair.2⟩,
    (data.after left (separate (by decide) (by decide) (by decide))).after right
      (separate (by decide) (by decide) (by decide)), changed.trans kept,
    (frame.trans (DerFrame.stack left (by decide) (by decide))).trans
      (DerFrame.stack right (by decide) (by decide)), ?_⟩
  rw [right _ _ (separate (by decide) (by decide) (by decide)),
    left _ _ (separate (by decide) (by decide) (by decide)),
    record.frame _ _ (separate (by decide) (by decide) (by decide)),
    caller _ _ (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide))]
  exact parser.path.links.2.2.2

/-- The constructor returns the original pair through the opcode link
and preserves the error at its actual heap address. -/
theorem DerRecord.construct (record : DerRecord w b)
    (parsed : DerParsed t y w) (result : DerReturned fault scratch u z c back y)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t) :
    ∃ d, DerConstructed m fault t b d :=
  record.constructWithFrame parsed result entry.signatureFrame parser.signatureFrame

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
