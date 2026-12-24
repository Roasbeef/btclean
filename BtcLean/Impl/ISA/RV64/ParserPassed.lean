import BtcLean.Impl.ISA.RV64.ParserArgs

/-!
  # The argument registers of the RV64 signature parser

  Seven registers hold the engine and the two slices. The callers of the
  parser use the same convention.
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

/-- The seven argument registers and the goroutine. -/
structure Passed (q : Args) (thread vm : Word) (keyLen sigLen : Nat) (r : Nat → Word) :
    Prop where
  /-- The goroutine. -/
  goroutine : r 27 = thread
  /-- The engine. -/
  engine : r 16 = vm
  /-- The public key. -/
  keyAt : r 10 = q.key ∧ r 11 = word keyLen ∧ r 12 = word q.keyCap
  /-- The signature. -/
  sigAt : r 13 = q.sig ∧ r 14 = word sigLen ∧ r 15 = word q.sigCap

end BtcLean.Impl.ISA.RV64.SigParse
