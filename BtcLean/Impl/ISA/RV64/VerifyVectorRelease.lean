import BtcLean.Impl.ISA.RV64.VerifyKeyHashRelease
import BtcLean.Impl.ISA.RV64.VerifyVectorCopyReads

/-!
  # Releasing the temporary digest

  Checked claims:
  * The linked return publishes the third slot before deleting the source buffer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (away)
open VerifySequenceFixture (imageIndex)

set_option maxRecDepth 65536

variable {r : Nat → Word}
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {u t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {out : State}
open BtcLean.Impl.ISA.SpendImages
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every reached copy publishes the stack ends and releases
the actual twenty-byte reader allocation before the stack check. -/
theorem Copied.vectorReleaseFrom (run : Copied ptr address array fresh signature key out u)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) (done : VectorHashed signature key ptr address array fresh out) :
    ∃ t, Released u t := by
  obtain ⟨loaded, ax⟩ :=
    origin.code size .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  obtain ⟨finish, cap⟩ := run.vectorEnds done
  obtain ⟨_, top, _, _, image, ex, _, _, stack⟩ := done
  have mapped := run.mapped (VerifySequenceFixture.kept (by decide +kernel))
    (away (by decide +kernel)) (away (by decide +kernel)) image
  have callee := run.mapped (VerifySequenceFixture.kept (by decide +kernel))
    (away (by decide +kernel)) (away (by decide +kernel)) loaded
  have arr := run.kept.1
  have write := stack.contents.2.2.2.1
  rw [arr] at write
  obtain ⟨_, _, _, _, _, _, _, pc, dst, slot, len, src, loop, _⟩ := run
  have s2 := (loop 2 (by decide)).trans top
  obtain ⟨call, path, target, link, arg, size, same, effect⟩ :=
    publishCall mapped ex s2 ((loop 9 (by decide)).trans origin.stack) dst slot len src
      write finish cap
  rw [← pc] at path
  obtain ⟨next, tail, check, regs, mem⟩ :=
    resumeAfterDelete (r := call.regs) (path.mapped mapped ex.2) ex
  rw [← link] at tail
  refine ⟨next, call, ⟨call.regs 1, call.regs, call.mem⟩, path, target, ?_, ?_, link,
    (same 2 (by decide)).trans s2, by decide, arg, by decide, size, effect,
    VerifySequencePool.atDelete target, link, tail, check, ?_, mem.trans effect⟩
  · rw [target]
    exact path.mapped callee ax.2
  · rw [target]
    exact ax
  rw [regs]
  exact same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
