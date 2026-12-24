import BtcLean.Impl.ISA.RV64.ParserParsed

/-!
  # The return of the RV64 signature parser

  The return goes to the only caller of the parser, ParseBaseSigVerifier.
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

/-- The state after the return of the parser. -/
structure Returned (p : Permissions) (H : GoHeap) (a : StackArea) (thread : Word) (out : Parsed)
    (method : UInt8) (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = btcdRV64ParseBaseSigVerifierBase + 134
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 80
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The hash type after success. -/
  method : out = .ready → t.regs 10 = method.toBitVec.zeroExtend 64
  /-- The error value. -/
  issue : Issue p H out (t.regs 11) (t.regs 12) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The caller's own link is unchanged. -/
  link : readLE t.mem (a.sp + 80) 8 = readLE m (a.sp + 80) 8

end BtcLean.Impl.ISA.RV64.SigParse
