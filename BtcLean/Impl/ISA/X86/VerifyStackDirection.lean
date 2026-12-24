import BtcLean.Impl.ISA.X86.VerifySequencePoolInsert
import BtcLean.Impl.ISA.X86.Direction

/-!
  # The direction flag after a push on x86-64

  The System V convention requires a clear direction flag at every call and
  return. The pool's replies follow it, and the linked instructions never
  change the flag.

  Checked claims:
  * Every reply of the pool returns with a clear flag.
  * A push of either kind ends with a clear flag, whatever it was before.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word)
open Core.SequencePool (payload)
open Eval.Payload Eval.Payload.Sequence
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {s t : State} {keep : Word → Prop} {stack old array buf ptr : Word}
  {d count next n : Nat}

/-- Every reply of the pool clears the flag. -/
theorem respond_direction (reply : respond s = some t) : t.directionFlag = false := by
  unfold respond at reply
  dsimp only at reply
  split_ifs at reply <;> cases reply
  all_goals first
    | exact (VerifyWitness.resume_direction s _).1
    | exact (VerifyWitness.resume_direction s (payload (issued s.mem))).1

/-- A push ends with a clear flag. -/
theorem placed_direction
    (via : Placed permissions keep respond 0 move sp low 0x6000 stack old array buf ptr
      d count next n s t) : t.directionFlag = false := by
  unfold Placed at via
  split at via
  · obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, ⟨_, _, reply, _⟩, path, _, last⟩, done⟩ := via
    exact done.direction.trans ((Eq.trans (CheckedTrace.direction (path.tail last))
      (respond_direction reply)))
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, _, _, reply, _, _, path⟩, transfer⟩ := via
  have clear := path.direction.trans (respond_direction reply)
  unfold SpareViaCopy at transfer
  split at transfer
  · exact transfer.direction.trans clear
  obtain ⟨_, copy, path⟩ := transfer
  obtain ⟨_, _, _, _, _, _, _, reply, _⟩ := copy
  exact path.direction.trans (respond_direction reply)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
