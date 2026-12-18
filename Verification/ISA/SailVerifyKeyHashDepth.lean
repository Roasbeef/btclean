import SailVerifyKeyHashResultCall

/-!
  # Releasing CHECKSIG operands before installing the Boolean

  Checked claims:
  * Both paths release the actual key and signature. Only a true
    decision reaches the measured one-byte allocation.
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

open Core.SequencePool (headers payload)
open Verify (templateLow)

variable {hash signature key : List UInt8} {ptr address array : Word}
  {s t v z out final : State} {ok : Bool}

/-- Both sized deletes use the original responder before the
interpreter constructs the Boolean vector. -/
theorem releaseBoth (step : OperandsReleased signature key ptr address array s t) :
    Across s t := by
  obtain ⟨_, first, second⟩ := step.path
  exact (deleteAt first).trans (deleteAt second)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A true decision reaches the one-byte allocation and the
stores publishing its pointer before the loop resumes. -/
theorem trueDepth (step : TrueDepth hash signature key ptr address s z) :
    Across s z := by
  obtain ⟨_, _, t, release, before, grant, after⟩ := step.path
  obtain ⟨call, path, pc, _, _, _, _, _, _, reply, _⟩ := grant.1
  have alloc : Across s t := (((releaseBoth release).trans (checked before)).trans
    (checked path)).tail (.inr ⟨reply, .inl pc⟩)
  exact alloc.trans (checked after)

/-- On either result the locking interpreter returns at the
checked link after releasing the reader allocation. -/
theorem normal (images : Loaded permissions Images s.mem)
    (prefixRun : Across s z) (exit : NormalExit hash z out) :
    PairedRun s (· = out) ∧ Loaded permissions Images out.mem := by
  obtain ⟨_, _, trace, _, release, ret⟩ := exit.1
  have ran := (prefixRun.trans (checked trace)).trans (deleteAt release)
  refine ⟨CoreSequence.finish images ran ret, ?_⟩
  obtain ⟨_, _, path, _, last, rfl⟩ := ret
  exact (paired images (ran.trans (checked (path.tail last)))).1

/-- The two measured Boolean layouts determine separate checked
interpreter paths and resume the same public caller. -/
theorem returnedBoolean (images : Loaded permissions Images s.mem)
    (step : if ok then TrueOutput hash signature key ptr address array s out
            else FalseOutput hash signature key ptr address array s out) :
    PairedRun s (· = out) ∧ Loaded permissions Images out.mem := by
  cases ok
  · obtain ⟨_, _, ⟨_, _, release, writes, _⟩, exit⟩ := step
    exact normal images ((releaseBoth release).trans (checked writes)) exit
  obtain ⟨_, _, depth, exit⟩ := step
  exact normal images (trueDepth depth) exit

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.releaseBoth
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.trueDepth
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.normal
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.returnedBoolean

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
