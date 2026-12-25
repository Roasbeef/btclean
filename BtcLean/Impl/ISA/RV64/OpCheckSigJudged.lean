import BtcLean.Impl.ISA.RV64.OpCheckSigPaused
import BtcLean.Impl.ISA.RV64.ParserParsed
import BtcLean.Impl.ISA.RV64.VerifierObject

/-!
  # The RV64 CHECKSIG opcode after the verifier constructor

  The opcode copies the returned object within its frame and tests the error
  value. A nil error leads to the call of Verify, and any other error to the
  error test.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.SigParse (Issue Object)
open BtcLean.Impl.ISA.Spend (Parsed)

/-- The state after the test of the constructor's error. -/
structure Judged (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (flags : Script.Flags) (script sig key : List UInt8) (method : UInt8) (answer : Parsed)
    (spent : Nat) (m : Memory) (t : State) : Prop where
  /-- Without an error the opcode goes on to Verify with the object in its
  frame. -/
  ready : answer = .ready → t.pc = btcdRV64OpcodeCheckSigBase + 2032 ∧
    Object c.witness c.vm c.slices c.cur key.length sig.length script.length method
      (a.sp + word 432) t.mem
  /-- With an error it goes on to the error test. -/
  failed : answer ≠ .ready → t.pc = btcdRV64OpcodeCheckSigBase + 1978
  /-- The base of the frame. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The error value. -/
  issue : Issue p H answer (t.regs 13) (t.regs 14) m t.mem
  /-- The facts of the call still hold. -/
  paused : Paused p H S V E a c flags script sig key spent m t.mem

end BtcLean.Impl.ISA.RV64.OpCheckSig
