import BtcLean.Impl.ISA.RV64.ParserInputs

/-!
  # The result of the signature parser

  The parser returns the hash type, the error of an encoding check, or the
  error that reports a failed parse. This module states the result for each
  input and how Go represents its error.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend (DerFailure Parsed)

set_option maxRecDepth 32768

/-- The Go error value for a result. -/
def Issue (p : Permissions) (H : GoHeap) (out : Parsed) (tag value : Word) (m heap : Memory) :
    Prop :=
  match out with
  | .encoding failure => Outcome p H (some failure) tag value m heap
  | .malformed => tag = btcdRV64ErrorStringITabBase ∧ value = btcdRV64ECDSAParseErrorBase
  | .ready => tag = 0 ∧ value = 0

end BtcLean.Impl.ISA.RV64.SigParse
