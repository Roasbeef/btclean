import BtcLean.Impl.ISA.RV64.EncodingRun
import BtcLean.Impl.ISA.RV64.ExecuteEncodingFrame
import BtcLean.Impl.ISA.RV64.ExecuteDerParser
import BtcLean.Impl.ISA.RV64.ExecuteParseBranch
import BtcLean.Impl.ISA.RV64.ExecuteParseResult
import BtcLean.Impl.ISA.RV64.ParseCall

/-!
  # The signature and key slices of the RV64 signature parser

  The parser and its callers pass the same two slices on, in the same
  registers.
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

/-- The two slices that the parser and its callers pass on. -/
structure Args where
  /-- The first byte of the public key. -/
  key : Word
  /-- The capacity of the key slice. -/
  keyCap : Nat
  /-- The first byte of the signature. -/
  sig : Word
  /-- The capacity of the signature slice. -/
  sigCap : Nat

end BtcLean.Impl.ISA.RV64.SigParse
