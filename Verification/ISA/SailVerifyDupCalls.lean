import SailVerifySplitCalls
import BtcLean.Impl.ISA.RV64.VerifyDupReturn

/-!
  # The paired RV64 Core OP_DUP interpreter call

  The locking interpreter copies the unlocking item into a temporary.
  It grows the full array, copies from the temporary to a new payload
  and frees the temporary. The original item stays in slot zero.

  Checked claims:
  * Each copy executes in the client for a single byte and calls
    the resolved memmove for a larger payload.
  * The OP_DUP handler, both sized releases and the actual return
    use only paired client steps and the explicit service replies.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreDup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (Images permissions respond)
open CoreSequence (Across PairedPath PairedRun checked allocate bulk fullCalls release)

set_option maxRecDepth 65536

variable {live : Word → Prop} {sp slot buf ptr array addr : Word}
  {bytes : List UInt8} {s t u : State}

/-- A temporary copy consists of checked instructions and at
most one call to the resolved library. -/
theorem copy {n : Nat}
    (path : Eval.Dup.ViaCopy permissions live respond coreRV64EvalScriptBase
      0x5300 sp buf ptr n s t) : Across s t := by
  unfold Eval.Dup.ViaCopy at path
  split at path
  · exact checked path
  exact bulk path

/-- Starting at EvalScript, the checked path reaches the OP_DUP
dispatch target, allocates and copies the temporary, grows the
stack and releases both the old array and the temporary. -/
theorem run (path : Eval.Dup.Run permissions live respond coreRV64EvalScriptBase
    0x5300 sp slot buf array addr bytes s t) : Across s t := by
  obtain ⟨_, _, _, start, calls, _, request, reply, _⟩ := path
  obtain ⟨_, entry, _, _, _, alloc, transfer, invoke⟩ := start
  have filled := ((checked entry).trans (allocate alloc)).trans (copy transfer)
  have grown := (checked invoke).trans (fullCalls calls)
  exact (filled.trans grown).trans (release request.1 request.2.1 reply)

/-- The verifier's fills lead to a paired OP_DUP interpreter run
ending at the very same return state. All executable images are
still loaded for the verifier's test and destruction of the stack. -/
theorem locking (loaded : Loaded permissions Images s.mem)
    (start : Memset.Via permissions VerifyWitness.fill respond [sp + 345, sp + 386] s t)
    (push : Verify.DupPushed permissions live respond 0 0x5300 sp slot buf array addr
      bytes t u) :
    PairedPath s t ∧ PairedRun t (· = u) ∧ Loaded permissions Images u.mem := by
  obtain ⟨_, _, path, tail, ret, step⟩ := push.1
  exact CoreSplit.call loaded start (run path) tail ret step

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.bulk
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSequence.fullCalls
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit.call
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreDup.copy
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreDup.run
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreDup.locking

end BtcLean.Impl.ISA.RV64.SailCheck.CoreDup
