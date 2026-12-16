import BtcLean.Impl.ISA.X86.VerifyUnlockParserImages

/-!
  # The x86-64 normalization and verification images

  Both entry spans come from the original ordered loader. The
  checker retains them through calls that respect its frame.

  Checked claims:
  * The executable normalization and verification images are present.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)
open Core.SequencePool (payload)
open Eval.PubKey
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key left right : List UInt8} {m heap : Memory}
  {y k b e w q s t : State}
variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {u out z a c d : State} {code : Nat} {output : List UInt8}


open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The two secp256k1 routines are mapped and executable in the same memory. -/
theorem Source.crypto {deep : Bool} [supplied : Core.CallerMemory (BitVec 64)]
    (h : Source hash m deep) (size : hash.length = 20) :
    (Mapped coreAMD64SecpSignatureNormalizeBase coreAMD64SecpSignatureNormalize m ∧
      UserSpan permissions.executable coreAMD64SecpSignatureNormalizeBase
        coreAMD64SecpSignatureNormalize.size) ∧
    (Mapped coreAMD64SecpVerifyBase coreAMD64SecpVerify m ∧
      UserSpan permissions.executable coreAMD64SecpVerifyBase coreAMD64SecpVerify.size) := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000))
  refine ⟨⟨?_, executable (by decide) (by decide +kernel)⟩,
    ⟨?_, executable (by decide) (by decide +kernel)⟩⟩
  · exact h.loaded
      (Segment.mappedWith (i := imageIndex coreAMD64SecpSignatureNormalizeBase) ok rfl)
      (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)
  exact h.loaded (Segment.mappedWith (i := imageIndex coreAMD64SecpVerifyBase) ok rfl)
    (executable (by decide) (by decide +kernel)) (held (by decide +kernel)) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
