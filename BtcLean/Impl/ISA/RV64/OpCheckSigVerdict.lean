import BtcLean.Impl.ISA.RV64.OpCheckSigPaused

/-!
  # The answer of the RV64 CHECKSIG opcode

  The opcode knows its answer at one of two places. Most runs reach a common
  test of the result byte. An empty signature has its own path, and there the
  opcode pushes false without a test.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)

/-- The state in which the opcode knows its answer. -/
structure Verdict (p : Permissions) (H : GoHeap) (S V E : Service) (a : StackArea) (c : Call)
    (flags : Script.Flags) (script sig key : List UInt8) (bit : Bool) (spent : Nat) (m : Memory)
    (t : State) : Prop where
  /-- Execution is at the test of the result byte, or at the push of false for
  an empty signature. -/
  site : (t.pc = btcdRV64OpcodeCheckSigBase + 2054 ∧
      t.regs 10 &&& 0xff = (if bit then 1 else 0) ∧ t.regs 11 = word sig.length ∧
      t.regs 16 = c.vm) ∨
    (t.pc = btcdRV64OpcodeCheckSigBase + 2384 ∧ sig = [] ∧ bit = false)
  /-- The base of the frame. -/
  stack : t.regs 2 = a.sp
  /-- The goroutine. -/
  thread : t.regs 27 = c.thread
  /-- The facts of the call still hold, and at most the cost was taken from the
  heap. -/
  paused : Paused p H S V E a c flags script sig key spent m t.mem

end BtcLean.Impl.ISA.RV64.OpCheckSig
