import SailExecuteReturnLoaded
import SailExecuteReturnCall
import SailExecuteRAM
import BtcLean.Impl.ISA.RV64.ExecuteSplitSpend

/-!
  # Sail pairing through the RV64 btcd script switch

  The two executions of DropN each request a copy of error 28.
  Only a false pop requests another copy, this time of error 10.
  The same concrete response that supplies each copied object
  preserves every byte in the first five allocation windows.

  Checked claims:
  * The first conversion reaches the locking Step with depth one.
  * The paired client reaches the two or three actual requests in order.
  * The final checked return has the original verdict and post-pop depth.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open PushFixture (ram ordinary)
open EngineWitness (respond live old prior)
open Execute (ViaConversion PushReturned SplitPushReturn)

set_option maxRecDepth 65536

variable {s t : State} {m : Memory} {vm g ra link code ptr len : Word}
  {protect : Word → Prop} {verdict : Bool}

variable {family : Word → Array (BitVec 8) → Prop}

private theorem aligned
    (h : ViaConversion (withinImages ram family) protect respond link code ptr len s t) :
    s.pc.toNat % 2 = 0 := by
  obtain ⟨call, _, path, pc, tail⟩ := h
  have even : call.pc.toNat % 2 = 0 := by rw [pc]; decide
  clear pc tail
  induction path with
  | refl => exact even
  | tail _ last ih => exact ih last.1

private theorem convert (sub : ExecSubset family) (gap : Gapped family)
    (text : Loaded ram family s.mem)
    (safe : ∀ a bytes, family a bytes → Span (prior 5) a bytes.size)
    (via : ViaConversion (withinImages ram family) protect respond link code ptr len s t)
    (even : t.pc.toNat % 2 = 0) :
    PairedConversion ram family (prior 5) respond link code ptr len s t ∧
      Loaded ram family t.mem := by
  obtain ⟨call, back, path, pc, mapped, ex, dest, ty, arg, fields, reply, _, _, tail⟩ := via
  obtain ⟨out, actual, resume, copy⟩ :=
    sub.runtime (PushFixture.conversion s) call path pc mapped ty arg
  have same := Option.some.inj (reply.symm.trans actual)
  subst out
  exact paired_conversion ordinary gap text safe
    ⟨call, back, path, pc, mapped, ex, dest, ty, arg, fields, reply, resume, copy, tail⟩ even

/-- Step reaches the locking script after one DropN. The second
DropN and the optional rejection then lead to the public return. -/
def PairedWith (family : Word → Array (BitVec 8) → Prop) (m : Memory)
    (vm ra g : Word) (s : State) (verdict : Bool) : Prop :=
  ∃ step before,
    PairedConversion ram family (prior 5) respond (btcdRV64DropNBase + 82)
      28 0x5b0457 46 s step ∧
    step.pc = btcdRV64EngineStepBase ∧ readLE step.mem (vm + 152) 8 = 1 ∧
    readLE step.mem (vm + 296) 8 = 1 ∧
    (if verdict then
       PairedConversion ram family (prior 5) respond (btcdRV64DropNBase + 82)
         28 0x5b0457 46 step before
     else ∃ u,
       PairedConversion ram family (prior 5) respond (btcdRV64DropNBase + 82)
         28 0x5b0457 46 step u ∧
       PairedConversion ram family (prior 5) respond
         (btcdRV64CheckErrorConditionBase + 340) 10 0x5ae763 44 u before) ∧
    PairedReturnIn ram family before (PushReturned live m old vm ra g 1 verdict)

/-- A checked split-script execution using the concrete responder
pairs with Sail through both script evaluations and the actual RET.
Each external conversion uses exactly its original request and reply. -/
theorem paired_with (sub : ExecSubset family) (gap : Gapped family)
    (text : Loaded ram family s.mem)
    (safe : ∀ a bytes, family a bytes → Span (prior 5) a bytes.size)
    (path : SplitPushReturn (withinImages ram family) live respond m old vm ra g s verdict) :
    PairedWith family m vm ra g s verdict := by
  obtain ⟨_, step, first, pc, idx, depth, _, before, after, ret, last, result, more⟩ := path
  obtain ⟨switch, loaded⟩ := convert sub gap text safe first (by rw [pc]; decide)
  refine ⟨step, before, switch, pc, idx, depth, ?_⟩
  have finish (atEnd : Loaded ram family before.mem) :
      PairedReturnIn ram family before (PushReturned live m old vm ra g 1 verdict) :=
    paired_end ordinary gap atEnd ⟨before, after, .refl, ret, last, result⟩
  split at more
  · rename_i accepted
    obtain ⟨run, image⟩ := convert sub gap loaded safe more last.1
    exact ⟨by rw [ite_eq_left accepted]; exact run, finish image⟩
  rename_i rejected
  obtain ⟨_, u, drop, err⟩ := more
  obtain ⟨run, next⟩ := convert sub gap loaded safe drop (aligned err)
  obtain ⟨failure, image⟩ := convert sub gap next safe err last.1
  exact ⟨by rw [ite_eq_right rejected]; exact ⟨u, run, failure⟩, finish image⟩

/-- Paired return for the original two-push caller's executable family. -/
def PairedReturn (m : Memory) (vm ra g : Word) (s : State) (verdict : Bool) : Prop :=
  PairedWith ReturnImages m vm ra g s verdict

/-- A checked split-script execution using the concrete responder
pairs with Sail through both script evaluations and the actual RET.
Each external conversion uses exactly its original request and reply. -/
theorem paired_return (text : Loaded ram ReturnImages s.mem)
    (safe : ∀ a bytes, ReturnImages a bytes → Span (prior 5) a bytes.size)
    (path : SplitPushReturn (withinImages ram ReturnImages) live respond m old vm ra g s verdict) :
    PairedReturn m vm ra g s verdict :=
  paired_with return_extends return_gap text safe path

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.paired_with
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.paired_return

end BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture
