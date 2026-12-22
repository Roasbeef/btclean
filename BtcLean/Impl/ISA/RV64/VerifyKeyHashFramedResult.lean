import BtcLean.Impl.ISA.RV64.VerifyKeyHashResultFrame

/-!
  # The RV64 signature result in the original calling frame

  The locking interpreter can retain a P2SH copy while it consumes
  both signature operands. Its live memory and the supplied flag
  word belong to the same call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Eval.Dup (LoopRegs)

variable {result : Bool}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the interpreter's continuation the original inputs and the
separate signature decision are both available. -/
structure FramedResult (hash signature key : List UInt8) (ptr address array : Word)
    (result : Bool) (v : State) (ctx : LoopFrame) : Prop where
  /-- The actual continuation checks the operation status next. -/
  pc : v.pc = coreRV64EvalScriptBase + 7352
  /-- The helper let the operation continue. -/
  success : v.regs 10 = 1
  /-- The caller can read the exact Boolean from its own frame. -/
  byte : readLE v.mem (child sp + 202) 1 = if result then 1 else 0
  /-- The dispatch slot identifies CHECKSIG. -/
  op : readLE v.mem (child sp + 204) 4 = 172
  /-- The reader no longer holds any token payload. -/
  readerHeader : Core.Output.Header v.mem (child sp + 312)
    (reader 20) (reader 20) (reader 20 + 20)
  /-- The depth calculation can reuse the inverse loaded before the call. -/
  inverse : v.regs 20 = 0xaaaaaaaaaaaaaaab
  /-- The signature and key are still the two active stack elements. -/
  active : Active hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) v ctx

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
