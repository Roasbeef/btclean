import BtcLean.Impl.ISA.RV64.EngineWitnessFlagKey
import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierParsed

/-!
  # RV64 key and signature parse responses on the flagged path

  The existing service computes each parse result from its measured
  argument. The linked caller makes the second request only if the
  first succeeds. Both responses may overwrite their private stack.

  Checked claims:
  * Key failure reaches the error block without a signature response.
  * Key success requests the exact selected signature body.
  * The engine fields, flag word and live caller regions survive all replies.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8} {sig : List UInt8}
  {m : Memory} {s t u v : State} {flags : Script.Flags}

/-- The selected branch and the caller's original fields remain
available when the parser is ready to return. -/
structure AnswerState (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (t w : State) : Prop where
  /-- Key failure or the signature response determined the reached continuation. -/
  exit : ParseExitWith (btcdFlagArgument flags) t method signature key w
  /-- The receiver still exposes the original flags and selected input fields. -/
  fields : ConstructorView m w.mem flags i
  /-- The caller's live regions are outside every permitted write. -/
  kept : Core.Heap.Preserved live old 296 m w.mem

/-- For all service scratch choices, the actual key response drives
the linked branch and only key success triggers a signature response. -/
theorem KeyParserCall.answers (call : KeyParserCall m flags i signature key method t u v)
    (entry : EncodingRequest m flags i signature key t u method)
    (parser : ParserCall m flags i signature key s t) (seq : PushSequence sig [signature, key]) :
    ParsedWith (btcdFlagArgument flags) t v method signature key
      (AnswerState m flags i signature key method t) := by
  have frame := KeyParserEntry.frameWith call.path entry.call
  have run := KeyParserEntry.branchWith call.path call.request
    (seq.bounds key (by simp)) frame parser.sigBytes (parser.code 5 rfl) (parser.code 0 rfl)
  apply run.continueWith
  intro w exit
  refine ⟨exit, ?_, parser.kept.trans exit.1.kept⟩
  apply parser.fields.after
  intro addr width read
  exact exit.2.1 _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
