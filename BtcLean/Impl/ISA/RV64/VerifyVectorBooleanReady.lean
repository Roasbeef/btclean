import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanReady
import BtcLean.Impl.ISA.RV64.VerifyVectorReuse

/-!
  # Reusing storage for the equality bit

  Checked claims:
  * The old duplicate slot provides one fresh byte independently of the original key length.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The one-byte result allocation is separate from the reader,
array, caller and the two original unlocking items. -/
theorem VectorHandlerHistory.booleanSpace
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (sa : signature.length ≤ 520) (kb : key.length ≤ 520) :
    Core.Heap.Fresh (retained ptr address array signature key)
      permissions.readable permissions.writable 0 0 (payload 2) 1 := by
  obtain ⟨_, _, space⟩ := origin.reuse sa kb
  have small {p : Word → Prop} (h : Span p (payload 2) 20) : Span p (payload 2) 1 := by
    simpa using h.field 0 1 (by decide)
  exact ⟨⟨space.1.1, small space.1.2.1, small space.1.2.2⟩, small space.2.1,
    by decide, by decide, away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
