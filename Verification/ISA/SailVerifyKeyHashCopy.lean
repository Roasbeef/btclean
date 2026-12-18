import SailVerifyKeyHashChecker
import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedReach

/-!
  # The paired checker key and signature copies

  Checked claims:
  * Both supported key lengths reach the resolved copy. The
    signature allocation and each copy branch retain all earlier
    accesses and the concrete service response.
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

variable {s t : State} {ptr address array : Word} {key signature hash : List UInt8}
  {r q : Nat → Word} {n : Nat} {keep : Word → Prop}

/-- The checker supplies the disjoint source and destination
intervals and the actual key width to the linked copy. -/
theorem transferKey (run : KeyTransfer address n s t) : SigPath s t := by
  obtain ⟨_, path, pc, link, top, _, dst, src, count, len, read, write, gap, reply, _⟩ := run
  have effect := keyCopyReply pc link top dst count len
  exact (SigPath.checked path).tail
    (.inr (serviceCopy pc reply effect src dst count (by omega) read write gap))

/-- A single-byte signature takes only client steps. Longer
signatures call the original bounded transfer service. -/
theorem transferSignature (run : SignatureTransfer keep ptr n s t) : SigPath s t := by
  rcases run with ⟨_, path⟩ | ⟨_, _, path, _, bulk⟩
  · exact SigPath.checked path
  exact (SigPath.checked path).trans (SigPath.across (CoreSequence.bulk bulk))

variable [Core.CallerMemory (BitVec 64)]

/-- The key arrives in the checker frame before the linked new
call returns a fresh vector for this signature. -/
theorem allocateSignature (run : CheckerAllocated hash signature key ptr address array r s t) :
    SigPath s t := by
  obtain ⟨_, _, copied, setup, alloc⟩ := run.path
  obtain ⟨_, path, _, move⟩ := copied.path
  obtain ⟨pc, _, _, _, _, _, _, reply, _⟩ := alloc
  have before := (SigPath.checked path).trans (transferKey move)
  exact before.trans (SigPath.across ((checked setup).tail (.inr ⟨reply, .inl pc⟩)))

/-- The checked capacity stores and chosen copy reach the actual
signature end-pointer update. -/
theorem copiedSignature
    (run : CheckerTransferred hash signature key ptr address array r q s t) :
    SigPath s t := by
  obtain ⟨_, path, copy, _⟩ := run.path
  exact (SigPath.checked path).trans (transferSignature copy)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.transferKey
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.transferSignature
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.allocateSignature
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.copiedSignature

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
