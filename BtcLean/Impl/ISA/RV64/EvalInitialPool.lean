import BtcLean.Impl.ISA.RV64.EvalInitialFinish
import BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime

/-!
  # Allocation choices for the null signature and key

  The first request is for the array alone. The first key byte
  cannot alias that allocation, even if the later array replaces it.

  Checked claims:
  * The leading slot and the key reader get separate allocations.
  * A full occupied slot triggers growth independently of the private index.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open StackItems (withRegion)
open Sequence
open VerifySequencePool (permissions respond)
open BtcLean.Impl.ISA.Core.SequencePool (Low Earlier headers reader)
open BtcLean.Impl.ISA.Core.StackItems (restrictFresh)

set_option maxRecDepth 65536

variable {live : Word → Prop} {sp a : Word} {s : State} {cap count n : Nat}

/-- The real stack-copy request returns a fresh one-slot array even
when there was no reader allocation. -/
theorem initialArray (low : Low live) (sp : Word) (s : State) :
    StackCopy.Runtime permissions live respond (coreRV64EvalScriptBase + -0x4b752)
      (sp + -112) s := by
  have reserve : Core.SequencePool.Reserved 0 live :=
    fun _ held => low.empty.reserve (cap := 0) (by decide) _ (.inl (.inl held))
  intro call _ pc _ _ _ _ ra arg
  exact ⟨_, VerifySequencePool.headerReply (count := 1) pc ra arg (by decide),
    VerifySequencePool.given_abi reserve (by decide) ..,
    restrictFresh (low.firstHeader VerifySequencePool.access (cap := 0) (by decide))
      (fun _ h => .inl h)⟩

/-- All original bytes precede the payload pool after the null push. -/
theorem earlierZero (low : Low live) : Earlier live [(0, [])] := by
  rw [Core.SequencePool.Earlier, withZero]
  exact fun a h => (low a h).trans_le (Nat.le_add_right ..)

/-- The null reader is ready for its first allocation, with the
already installed null item protected. -/
theorem keyReader (low : Low live) (sp : Word) (s : State) :
    Payload.Runtime permissions (withRegion live (headers 1) 24)
      respond coreRV64EvalScriptBase sp s := by
  have safe := (earlierZero low).belowReader (count := 1) (by decide) (by decide)
  rw [withZero] at safe
  exact VerifySequencePool.allocator (cap := 0) safe (by decide) _ _

/-- Replacing a full one-element array chooses the payload slot from
the actual request size, irrespective of the previous private marker. -/
theorem keyInsert (low : Low live) (bound : n ≤ 520) (s : State) :
    InsertHeap permissions (retain live [(0, [])] (reader n) n) respond coreRV64EvalScriptBase
      0x5300 (headers 1) (reader n) 1 1 n s :=
  VerifySequencePool.insertionAt (earlierZero low) (by decide) (by decide)
    bound bound (fun ne => (ne rfl).elim)

end BtcLean.Impl.ISA.RV64.Eval.Payload.Initial
