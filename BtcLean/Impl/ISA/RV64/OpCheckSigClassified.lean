import BtcLean.Impl.ISA.RV64.OpCheckSigPaused
import BtcLean.Impl.ISA.RV64.ParserParsed

/-!
  # The RV64 CHECKSIG opcode after the error test

  errors.As says whether the error of the constructor is a script error. The
  opcode still has the error in its frame.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.SigParse (Issue)
open BtcLean.Impl.ISA.Spend (Parsed)

/-- The state after the return of errors.As. -/
structure Classified (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (flags : Script.Flags) (script sig key : List UInt8) (answer : Parsed) (tag value : Word)
    (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Execution is after the call. -/
  pc : t.pc = btcdRV64OpcodeCheckSigBase + 2016
  /-- The base of the frame. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The low byte of the result register says whether the error is a script
  error. -/
  bit : t.regs 10 &&& 0xff = if tag = btcdRV64ErrorITabBase then 1 else 0
  /-- The error in the frame. -/
  words : readLE t.mem (a.sp + 384) 8 = tag ∧ readLE t.mem (a.sp + 728) 8 = value
  /-- The error value. -/
  issue : Issue p H answer tag value m t.mem
  /-- The facts of the call still hold. -/
  paused : Paused p H S V E a c flags script sig key spent m t.mem

end BtcLean.Impl.ISA.RV64.OpCheckSig
