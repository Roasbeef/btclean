import BtcLean.Impl.ISA.RV64.VerifyKeyHashFramedResult
import BtcLean.Impl.ISA.RV64.VerifyVectorActive

/-!
  # The linked CHECKSIG result for an array with optional buffers
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {ptr address array : Word} {hash signature key : List UInt8} {v : State}
open VerifyWitness (sp)
open Core.SequencePool (reader)
open Verify (child)
variable {result : Bool}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the interpreter's continuation the original inputs and the
separate signature decision are both available. -/
structure VectorFramedResult (hash signature key : List UInt8) (ptr address array : Word)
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
  active : VectorActive hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) v ctx

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
