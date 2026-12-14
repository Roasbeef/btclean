import BtcLean.Impl.ISA.RV64.VerifySplitUnlock
import BtcLean.Impl.ISA.RV64.EvalSplitRuntime
import BtcLean.Impl.ISA.RV64.VerifySequencePoolRuntime

/-!
  # The RV64 allocation pool across two Core scripts

  Both interpreter invocations start with a fresh reader. The first
  releases its reader before control returns to VerifyScript. The
  second inherits a full array, so its doubled header request sets
  the allocation index regardless of the prior private word.

  Checked claims:
  * The pool supplies the first reader, array, payload and release.
  * The reached first insertion determines both inherited addresses.
  * The second reader protects the inherited array and payload. The
    same service then supplies growth, copy and release responses.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open SequencePool

variable {live : Word → Prop} {sp guard fn buf fresh ptr : Word} {r : Nat → Word}
  {m : Memory} {s t : State} {n : Nat} {bytes next : List UInt8}

/-- Every reached first interpreter call has the reader, initial
stack and cleanup responses for the given payload size. -/
theorem unlockHeap (low : Low live) (size : n ≤ 520) :
    Verify.UnlockPayloadHeap permissions live fn 0x5300 respond 0 sp guard r m n := by
  intro start _ _
  exact ⟨readerRuntime low _ _, initial low size _ _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => releases _ _ _ _ _⟩

/-- The first linked insertion puts the one-slot array and the
unlocking item at the expected pool addresses. -/
theorem inherited
    (pushed : Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300 sp
      buf fresh ptr bytes s t) :
    fresh = headers 1 ∧ ptr = payload 0 := by
  obtain ⟨⟨_, _, ⟨_, _, _, insert, _⟩, _⟩, _⟩ := pushed
  obtain ⟨array, data, _⟩ := first insert
  exact ⟨array, data⟩

/-- The locking interpreter can allocate its reader with the first
item live, grow the full stack and retire the old header and reader.
The doubled array request supplies the depth for the new payload. -/
theorem splitRuntime (low : Low live)
    (pushed : Verify.Pushed permissions live respond coreRV64EvalScriptBase 0x5300 sp
      buf fresh ptr bytes s t)
    (firstSize : bytes.length ≤ 520) (secondSize : next.length ≤ 520) (u : State) :
    Eval.Payload.Sequence.SplitRuntime permissions live respond coreRV64EvalScriptBase
      0x5300 (Verify.child sp) [(ptr, bytes)] fresh next u := by
  obtain ⟨rfl, rfl⟩ := inherited pushed
  have early : Earlier live [(payload 0, bytes)] := low.empty.append (by decide) firstSize
  refine ⟨allocator (cap := 0) (early.belowReader (by simp) (by decide : 1 ≤ 2000))
    (by decide) _ _, ?_, fun _ _ _ _ _ _ _ _ _ => releases _ _ _ _ _⟩
  intro dest start read _ _
  obtain ⟨rfl, _⟩ := readerAddress read secondSize
  exact insertionAt early (by simp) (by decide) secondSize secondSize (by simp)

end BtcLean.Impl.ISA.RV64.VerifySequencePool
