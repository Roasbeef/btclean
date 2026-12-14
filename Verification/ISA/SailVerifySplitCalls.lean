import SailVerifySequenceReturn
import BtcLean.Impl.ISA.RV64.VerifySplitSpend

/-!
  # RV64 Core interpreter calls on either side of the script boundary

  Each pair of fills ends at an EvalScript entry. The first call allocates
  one slot. The next call grows that full array, keeping its first payload.
  Each call releases its own reader and returns to the verifier.

  Checked claims:
  * Both call paths pair the actual return instruction in Sail.
  * The verifier can fetch its linked images after each return.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open CoreSequence (Across PairedPath PairedRun checked aligned paired finish fills)
open VerifyWitness (fill)

set_option maxRecDepth 65536

open CoreSequence (allocate insertion place release)

variable {s t u : State} {sp buf fresh ptr array addr : Word}
  {live : Word → Prop} {first second : List UInt8}

/-- The fills and client path reach the interpreter return in both
machines, preserving the full set of loaded images. -/
theorem call {targets : List Word} {back before : State}
    (loaded : Loaded permissions Images s.mem)
    (start : Memset.Via permissions fill respond targets s t)
    (run : Across t back) (trace : CheckedTrace permissions back before)
    (ret : ∃ width, fetch before = some (.jalr 0 1 0, width))
    (step : CheckedStep permissions before u) :
    PairedPath s t ∧ PairedRun t (· = u) ∧ Loaded permissions Images u.mem := by
  obtain ⟨entry, path⟩ := paired loaded (fills start)
  exact ⟨path (aligned (run.trans (checked trace)) step.1),
    finish entry run ⟨before, u, trace, ret, step, rfl⟩,
    (paired entry (run.trans (checked (trace.tail step)))).1⟩

/-- The unlocking allocation, initial insertion and reader release lead
to the paired interpreter return with the first occupied slot. -/
theorem unlocking (loaded : Loaded permissions Images s.mem)
    (start : Memset.Via permissions fill respond [sp + 217, sp + 258] s t)
    (push : Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300
      sp buf fresh ptr first t u) :
    PairedPath s t ∧ PairedRun t (· = u) ∧ Loaded permissions Images u.mem := by
  obtain ⟨_, _, ⟨_, _, read, add, _, request, reply, _⟩, path, ret, step⟩ := push.1
  have run := (allocate read).trans (insertion add)
  exact call loaded start (run.trans (release request.1 request.2.1 reply)) path ret step

/-- The locking interpreter allocates a new reader, grows the inherited
stack and releases its reader before the second paired return. -/
theorem locking (loaded : Loaded permissions Images s.mem)
    (start : Memset.Via permissions fill respond [sp + 345, sp + 386] s t)
    (push : Verify.SplitPushed permissions live respond 0 0x5300 sp fresh ptr array addr
      first second t u) :
    PairedPath s t ∧ PairedRun t (· = u) ∧ Loaded permissions Images u.mem := by
  obtain ⟨_, _, ⟨_, _, _, read, add, _, _, request, reply, _⟩, path, ret, step⟩ := push.1
  have run := (allocate read).trans (place add)
  exact call loaded start (run.trans (release request.1 request.2.1 reply)) path ret step

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit.unlocking
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit.locking

end BtcLean.Impl.ISA.RV64.SailCheck.CoreSplit
