import BtcLean.Impl.ISA.X86.VerifyUnlockCompareControl

/-!
  # The x86-64 SignatureHash image in the live caller

  The loader installs the hash routine immediately before the
  checker in its ordered segment table. External reads retain
  these bytes throughout the interpreter and helper calls.

  Checked claims:
  * Each preserved source contains the mapped executable hash routine.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.EvalImages

set_option maxRecDepth 65536

/-- The linked SignatureHash body is executable and remains mapped in
the same memory as the scripts and checker fields. -/
theorem Source.signatureHash [supplied : Core.CallerMemory (BitVec 64)]
    {hash : List UInt8} {m : Memory} (h : Source hash m) (size : hash.length = 20) :
    Mapped coreAMD64SignatureHashBase coreAMD64SignatureHash m ∧
    UserSpan permissions.executable coreAMD64SignatureHashBase coreAMD64SignatureHash.size := by
  have ok := ordered ((Spend.keyHashLength size).le.trans (by decide))
  have ex : UserSpan permissions.executable coreAMD64SignatureHashBase
      coreAMD64SignatureHash.size := executable (by decide) (by decide +kernel)
  exact ⟨h.loaded (Segment.mappedWith (i := imageIndex coreAMD64SignatureHashBase) ok rfl)
    ex (held (by decide +kernel)) (by decide), ex⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
