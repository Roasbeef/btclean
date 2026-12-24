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
open BtcLean.Impl.ISA.Spend (DerFailure keyParses signatureParses)

set_option maxRecDepth 32768

/-- What the parser makes of a signature and a key. -/
inductive Parsed where
  /-- The signature breaks a DER rule, and the script fails. -/
  | encoding (failure : DerFailure)
  /-- The key or the signature does not parse, and the check is false. -/
  | malformed
  /-- Both parse, and the check goes on. -/
  | ready

/-- The result of the parser. -/
def parsed (flags : Script.Flags) (sig key : List UInt8) : Parsed :=
  match fault flags sig with
  | some failure => .encoding failure
  | none => if keyParses key && signatureParses sig.dropLast then .ready else .malformed

/-- The Go error value for a result. -/
def Issue (p : Permissions) (H : GoHeap) (out : Parsed) (tag value : Word) (m heap : Memory) :
    Prop :=
  match out with
  | .encoding failure => Outcome p H (some failure) tag value m heap
  | .malformed => tag = btcdRV64ErrorStringITabBase ∧ value = btcdRV64ECDSAParseErrorBase
  | .ready => tag = 0 ∧ value = 0

end BtcLean.Impl.ISA.RV64.SigParse
