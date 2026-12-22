import BtcLean.Impl.ISA.X86.EngineWitnessFlagKey
import BtcLean.Impl.ISA.X86.EngineWitnessVerifierParsed

/-!
  # x86-64 key and signature parse responses on the flagged path

  The existing service computes each parse result from its measured
  argument. The linked caller makes the second request only if the
  first succeeds. Both responses may overwrite their private stack.

  Checked claims:
  * Key failure reaches the error block without a signature response.
  * Key success requests the exact selected signature body.
  * The engine fields, flag word and live caller regions survive all replies.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (live old separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8} {sig : List UInt8}
  {m : Memory} {a s t u v : State} {flags : Script.Flags}

/-- The selected branch and the caller's original fields remain
available when the parser is ready to return. -/
structure AnswerState (m : Memory) (flags : Script.Flags) (i : Nat)
    (signature key : Script.Token) (method : UInt8) (t w : State) : Prop where
  /-- Key failure or the signature response determined the reached continuation. -/
  exit : ParseExit t method signature key w
  /-- The receiver still exposes the original flags and selected input fields. -/
  fields : ConstructorView m w.mem flags i
  /-- The caller's live regions are outside every permitted write. -/
  kept : Core.Heap.Preserved live old 296 m w.mem

/-- For all service scratch choices, the actual key response drives
the linked branch and only key success triggers a signature response. -/
theorem KeyParserCall.answers (call : KeyParserCall m flags i signature key method t u v)
    (parser : ParserCall m flags i signature key s t)
    (verifier : VerifierCall m flags i sig signature key a s)
    (seq : PushSequence sig [signature, key]) :
    Parsed t v method signature key
      (AnswerState m flags i signature key method t) := by
  have gap := (parser.separatedAt (atAddr := 0x7000) (count := parseExtent) verifier seq
    (separate (by decide) (by decide) (by decide))).2
  have run := KeyParserEntry.branchWith call.path call.request
    (seq.bounds key (by simp)) parser.sigBytes gap (parser.code 3 rfl) (parser.code 0 rfl)
  apply run.continueWith
  intro w exit
  refine ⟨exit, ?_, parser.kept.trans exit.1.kept⟩
  apply parser.fields.after
  intro addr width read
  exact exit.1.frame _ _ (read.apart (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide)))

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
