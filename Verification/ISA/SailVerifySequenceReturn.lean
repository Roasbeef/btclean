import SailVerifySequenceLoop
import BtcLean.Impl.ISA.RV64.VerifyStackExcessSpend

/-!
  # Paired EvalScript and VerifyScript returns

  Both depth branches release the temporary reader before returning
  from the interpreter. The verifier then destroys every occupied
  slot and releases the header array. Start the second paired path
  at the exact machine state returned by the first.

  Checked claims:
  * The linked interpreter call returns at its actual paired RET.
  * The verifier runs through the destructor and its paired RET.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open VerifySequencePool (Images permissions respond)
open Eval.Payload
open Core.StackItems (Items)

variable {s t u : State} {sp array buf link ptr size : Word} {cap count : Nat}
  {live keep : Word → Prop} {items : Items}

/-- From the caller's entry, the paired instructions reach the same
locking call. Its loop releases the reader before the paired return,
which preserves the executable images for the rest of the verifier. -/
theorem interpreter {targets : List Word} {last back before : State}
    (loaded : Loaded permissions Images s.mem)
    (start : Memset.Via permissions VerifyWitness.fill respond targets s t)
    (body : Sequence.Reached permissions live respond coreRV64EvalScriptBase 0x5300
      sp t items array count buf cap last)
    (free : ViaDelete permissions keep respond coreRV64EvalScriptBase sp buf cap last back)
    (path : CheckedTrace permissions back before)
    (ret : ∃ n, fetch before = some (.jalr 0 1 0, n))
    (step : CheckedStep permissions before u) :
    PairedPath s t ∧ PairedRun t (· = u) ∧ Loaded permissions Images u.mem := by
  obtain ⟨_, req, reply, _⟩ := free
  have run := (reached body).trans (release req.1 req.2.1 reply)
  obtain ⟨entry, prefixRun⟩ := paired loaded (fills start)
  exact ⟨prefixRun (aligned (run.trans (checked path)) step.1),
    finish entry run ⟨before, u, path, ret, step, rfl⟩,
    (paired entry (run.trans (checked (path.tail step)))).1⟩

private theorem deleted
    (run : Verify.ViaDelete permissions live respond coreRV64VerifyScriptBase
      sp link ptr size s t) : Across s t := by
  obtain ⟨_, req, reply, _⟩ := run
  exact release req.1 req.2.1.1 reply

private theorem destroy (run : Verify.StackDeleted permissions live respond
    coreRV64VerifyScriptBase sp array count items s t) : Across s t := by
  induction items generalizing s with
  | nil => exact deleted run
  | cons item _ ih =>
    obtain ⟨ptr, bytes⟩ := item
    obtain ⟨_, free, tail⟩ := run
    exact (deleted free).trans (ih tail)

/-- All payload releases and the capacity-sized array release lead
to a paired ordinary return carrying the full caller postcondition. -/
theorem cleanup {post : State → Prop}
    (loaded : Loaded permissions Images s.mem) (trace : CheckedTrace permissions s t)
    (run : Verify.ThroughStack permissions live respond coreRV64VerifyScriptBase
      sp array count items t post) : PairedRun s post := by
  obtain ⟨_, _, start, _, frees, done⟩ := run
  exact finish loaded ((checked (trace.trans start)).trans (destroy frees)) done

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.interpreter
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.cleanup

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence
