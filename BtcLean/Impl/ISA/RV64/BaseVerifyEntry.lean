import BtcLean.Impl.ISA.RV64.ExecuteLegacyDigestCall
import BtcLean.Impl.ISA.RV64.LegacyDigest
import BtcLean.Impl.ISA.RV64.RemovalRun
import BtcLean.Impl.ISA.RV64.BaseVerifySite
import BtcLean.Impl.ISA.Spend.DeletionParses

/-!
  # The entry of the RV64 base verifier

  The Verify method takes the receiver in one register and finds everything
  else through it. The addresses are arbitrary.
-/

namespace BtcLean.Impl.ISA.RV64.BaseVerify

open BtcLean.Script (pushEncoding findAndDelete)
open BtcLean.Script.Sighash (legacyBody)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute (callRemoval callLegacyDigest removalSetup)
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {c : Call}
  {code sig key result : List UInt8} {method : UInt8} {m heap base : Memory}
  {spent more size width : Nat} {s t : State} {r : Nat → Word}

/-- The registers at the entry of the method. -/
structure Entry (c : Call) (s : State) : Prop where
  /-- Execution is at the first instruction. -/
  pc : s.pc = btcdRV64BaseSigVerifierVerifyBase
  /-- The return link. -/
  back : s.regs 1 = c.back
  /-- The caller's stack pointer. -/
  stack : s.regs 2 = c.sp + 160
  /-- The goroutine. -/
  thread : s.regs 27 = c.thread
  /-- The receiver. -/
  ptr : s.regs 10 = c.ptr

end BtcLean.Impl.ISA.RV64.BaseVerify
