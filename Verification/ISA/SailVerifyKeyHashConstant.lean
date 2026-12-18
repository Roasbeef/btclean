import SailVerifyKeyHashEnding
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubSingle

/-!
  # Sail correspondence for the missing-output SINGLE digest

  Checked claims:
  * The measured mode and output check lead to the concrete
    32-byte copy and a checked return to the same caller.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable {s t : State} {body : TxBody} {i : Nat} {method : UInt8}

/-- The original fixed-width response copies the pinned 32 bytes
to the exact writable result span and uses the reached link. -/
theorem constant (copied : ConstantCopied s t) : SigPath s t := by
  obtain ⟨_, steps, pc, link, top, _, dst, src, len, read, write, gap, reply, _⟩ := copied.path
  have expected := legacyCopyReply pc link top dst src len
  exact (SigPath.checked steps).tail
    (.inr (serviceCopy pc reply expected src dst len (by decide) read write gap))

/-- The mode dispatch, result copy and linked return reach the
original checker with every executable image available. -/
theorem single (images : Loaded permissions Images s.mem)
    (run : SinglePath body i method s t) :
    SigReturn s t ∧ Loaded permissions Images t.mem := by
  obtain ⟨_, _, choice, copied, ret⟩ := run
  exact ending images ((SigPath.checked choice.path).trans (constant copied)) ret

/-- The checker's returned pointer and all 32 actual result
bytes agree with the specified digest. -/
theorem bytes {digest : Hash256} (post : HashPost s t digest) :
    ShaReply.argument t.mem (t.regs 10) 32 = digest.bytes := by
  rw [post.result]
  exact ShaReply.reads (by rw [Hash256.bytes, digest.2]; rfl)
    (by rw [Hash256.bytes, digest.2]; decide)
    post.bytes.contents

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.constant
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.single
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.bytes

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
