import SailVerifyKeyHashFrame

/-!
  # RV64 paired calls between the four hash responses

  SHA-256 writes its digest to an interpreter temporary.
  The checked RIPEMD-160 constructor returns before the caller
  reloads that temporary as a 32-byte input.

  Checked claims:
  * After each response, Sail pairs the checked client path to
    the next call on the same memory.
  * The RIPEMD-160 input slice contains the SHA-256 key digest.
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

variable [Core.CallerMemory (BitVec 64)]
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u t : State} {one two three : Memory}

/-- From the SHA-256 Write response, the vector checks reach the
linked Finalize call with all executable images still installed. -/
theorem sha (images : Loaded permissions Images x.mem)
    (call : Finalizing sig hash signature key ptr address array fresh one x z) :
    PairedPath (afterWrite one x) z ∧ Loaded permissions Images z.mem := by
  have before := localFrame images (writeFrame call.writing.context one)
  obtain ⟨loaded, path⟩ := paired before (checked call.trace)
  exact ⟨path (by rw [call.target]; decide), loaded⟩

/-- From the SHA-256 Finalize response, the paired client runs
the RIPEMD-160 constructor and passes exactly the measured digest. -/
theorem ripemd (images : Loaded permissions Images z.mem)
    (write : RipemdWriting sig hash signature key ptr address array fresh one two x z v w u) :
    PairedPath (afterFinalize two z) v ∧ PairedPath v w ∧ PairedPath w u ∧
    ShaReply.argument u.mem (u.regs 11) (u.regs 12) = Sha256.sha256 key ∧
    Loaded permissions Images u.mem := by
  obtain ⟨ctor, init, link, _, _, target, _, _, _, src, len, _, _, _, digest, _⟩ := write
  have before := localFrame images (ctor.1.frames two).1
  obtain ⟨entry, called⟩ := paired before (checked ctor.2.1)
  obtain ⟨ready, run⟩ := paired entry (checked init.1)
  obtain ⟨last, invoked⟩ := paired ready (checked link)
  refine ⟨called (by rw [ctor.2.2.2.2.1]; decide), run (by rw [init.2.1]; decide),
    invoked (by rw [target]; decide), ?_, last⟩
  rw [src]
  exact ShaReply.reads (by rw [len, Sha256.sha256_length]; rfl)
    (by rw [Sha256.sha256_length]; decide) digest

/-- The RIPEMD-160 Write response leads to Finalize at the
actual linked address without changing any executable image. -/
theorem finalize (images : Loaded permissions Images u.mem)
    (call : RipemdFinalizing sig hash signature key ptr address array fresh one two three
      x z v w u t) :
    PairedPath (ripemdWritten three u) t ∧ Loaded permissions Images t.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, ctx, _⟩ := call.1
  have frame : Scan.Framed u.mem (ripemdWritten three u).mem 0x7000 3224 := by
    intro a n gap
    exact ripemdWriteRead ctx three (by simpa using gap.storeField 0 scratchSize (by decide))
      (gap.storeField 2784 96 (by decide))
  obtain ⟨loaded, path⟩ := paired (localFrame images frame) (checked call.2.1)
  exact ⟨path (by rw [call.2.2.2.2.1]; decide), loaded⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.sha
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ripemd
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.finalize

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
