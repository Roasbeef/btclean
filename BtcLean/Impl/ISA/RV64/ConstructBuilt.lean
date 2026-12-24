import BtcLean.Impl.ISA.RV64.VerifierObject

/-!
  # The return of the RV64 base verifier constructor

  The constructor writes the object to the frame of its caller, or it returns
  the error of the parser.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Spend (Parsed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute

set_option maxRecDepth 32768

/-- The state after the return of the constructor. -/
structure Built (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word) (q : Args)
    (cur : Cursor) (keyLen sigLen size : Nat) (method : UInt8) (answer : Parsed) (spent : Nat)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = btcdRV64OpcodeCheckSigBase + 1728
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = a.sp + 288
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = thread
  /-- The verifier after success. -/
  object : answer = .ready →
    Object vm q cur keyLen sigLen size method (a.sp + 296) t.mem
  /-- The error value. -/
  issue : Issue p H answer (t.regs 10) (t.regs 11) m t.mem
  /-- Only the stack area changed, and at most the cost was taken from the
  heap. -/
  step : a.Step H spent m t.mem
  /-- The caller's own link is unchanged. -/
  link : readLE t.mem (a.sp + 288) 8 = readLE m (a.sp + 288) 8

/-- Writes to the two local records and to the result. -/
def Inside (a : StackArea) (m heap : Memory) : Prop :=
  ∀ x n, DisjointRead (a.sp + 64) 224 x n → DisjointRead (a.sp + 296) 288 x n →
    readLE heap x n = readLE m x n

end BtcLean.Impl.ISA.RV64.SigParse
