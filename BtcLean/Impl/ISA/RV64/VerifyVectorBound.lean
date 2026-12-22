import BtcLean.Impl.ISA.RV64.VerifyKeyHashBound
import BtcLean.Impl.ISA.RV64.VerifyVectorSigCall

/-!
  # The interpreter slots at CHECKSIG for a nullable signature

  Checked claims:
  * The reached helper sees the original flags, base version, execution data and checker.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {s a b c : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The call registers contain the locking arguments of the original verifier. -/
theorem VectorAtSigCall.bind {ctx : LoopFrame}
    (h : VectorAtSigCall hash signature key ptr address array s t ctx) :
    SigContext t ctx.flags := by
  have state := h.entry.2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, start, flags, record, checker⟩ := state.control
  obtain ⟨_, _, _, _, ⟨_, _, a, b, c, d⟩, stop, version, _⟩ := h.args
  exact ⟨a.trans start, stop, b.trans record, c.trans flags, d.trans checker,
    version.trans state.baseVersion⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
