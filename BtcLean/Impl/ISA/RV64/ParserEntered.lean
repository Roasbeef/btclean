import BtcLean.Impl.ISA.RV64.ParserReturned

/-!
  # The entry of the RV64 signature parser

  The parser is entered from its only caller, ParseBaseSigVerifier.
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

/-- The state at the entry of the parser. -/
structure Entered (a : StackArea) (thread vm : Word) (q : Args) (keyLen sigLen : Nat)
    (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64ParseBaseSigAndPubkeyBase
  /-- The return link. -/
  link : s.regs 1 = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = a.sp + 80
  /-- The arguments. -/
  passed : Passed q thread vm keyLen sigLen s.regs

end BtcLean.Impl.ISA.RV64.SigParse
