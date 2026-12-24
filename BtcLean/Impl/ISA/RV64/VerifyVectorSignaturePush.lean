import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushReach

/-!
  # Building the signature push beside any key vector

  The builder reads only the signature vector. Its external buffer must
  avoid both operands, whichever of them own an allocation.

  Checked claims:
  * Every checked CHECKSIG call with a nonempty signature of at most 520
    bytes returns from the builder with the canonical push.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open Core.SequencePool (signatureBuffer)

set_option maxRecDepth 65536

variable {ptr address array : Word} {hash signature key : List UInt8} {s t : State}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The P2PKH handler returns from the inline or the external builder path
with both original vectors still in the caller's stack. -/
theorem VectorAtSigCall.push {ctx : LoopFrame}
    (h : VectorAtSigCall hash signature key ptr address array s t ctx)
    (signed : 0 < signature.length) (bound : signature.length ≤ 520)
    (space : BeforeBuffer ptr address array signature key)
    (guard : readLE t.mem 0x6028 8 = 0xc0ffee) (size : hash.length = 20) :
    ∃ data b out, BuiltPush hash signature key ptr address array data s t b out ctx := by
  obtain ⟨data, b, out, built⟩ := (h.toSigCall signed guard size).push bound space
  exact ⟨data, b, out, built, h, size⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
