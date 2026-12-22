import BtcLean.Impl.ISA.RV64.VerifyKeyHashPass
import BtcLean.Impl.ISA.RV64.VerifyVectorPopDepth

/-!
  # The checked return from a successful comparison
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {v u t : State}
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A matching comparison crosses popstack and its sized delete
before the two-item limit check resumes the interpreter. -/
def VectorEqualSuccess (hash signature key : List UInt8) (ptr address array : Word)
    (t v : State) (ctx : LoopFrame := plainLoop) : Prop :=
  (∃ u, DeleteAt (payload 2) 1 (coreRV64EvalScriptBase + 6442) t u ∧
    CheckedTrace permissions u v) ∧
  v.pc = coreRV64EvalScriptBase + 508 ∧
  VectorActive hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) v ctx

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
