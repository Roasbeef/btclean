import BtcLean.Impl.ISA.RV64.VerifyNullResumed
import BtcLean.Impl.ISA.RV64.VerifyNullResultFrame

/-!
  # Resuming the interpreter with a false decision

  Checked claims:
  * The same interpreter dispatch reaches the helper and returns with the decision byte cleared.
  * The caller retains the two vector headers, saved stack and witness record.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Core.SequencePool (payload)
open VerifySequencePool (permissions)
open VerifyWitness (away)
open Verify
open KeyHash (VectorAtSigCall VectorEntered NullSigCall NullSigResult VectorFramedResult)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {sig hash : List UInt8} {key : Script.Token} {flags : Flags} {array fresh : Word}
  {s t out w z : State} {empty : Bool}

/-- The interpreter dispatched this helper with a null signature, and
it returned a false item without overwriting the saved stack or witness. -/
structure NullResult (flags : Flags) (hash key : List UInt8) (array : Word)
    (s w z v : State) (empty : Bool) : Prop where
  /-- The same state links the selector, helper, checker and helper return. -/
  path : ∃ first u, VectorAtSigCall hash [] key 0 (payload 1) array z first
      (lockingFrame flags s w) ∧
    NullSigCall hash key (payload 1) array z first (registers flags 13) ∧
    NullSigResult first u v
  /-- The decision byte and original vector slots are live at the interpreter continuation. -/
  state : VectorFramedResult hash [] key 0 (payload 1) array false v (lockingFrame flags s v)
  /-- The two stack frames still refer to the same input. -/
  caller : NullReturnState flags key s v.mem
  /-- The witness cursor pair still represents the selected input. -/
  view : WitnessView permissions v.mem 0x4900 empty

/-- The actual CHECKSIG dispatch on an empty signature returns false
for every admitted key, with its original interpreter frame intact. -/
theorem NullHashEntry.result
    (h : NullHashEntry flags sig hash key array fresh s t)
    (seq : Spend.EmptySignaturePush sig key) (size : hash.length = 20)
    (pub : NullPublished flags hash key.data array fresh s t out w)
    (start : VectorEntered hash [(0, []), (payload 1, key.data)] array 4 4
      (0x10000 + 25) 172 2240 z (lockingFrame flags s w))
    (view : WitnessView permissions z.mem (s.regs 18) empty) :
    ∃ v, NullResult flags hash key.data array s w z v empty := by
  obtain ⟨first, entry, args, frame⟩ := h.invoke seq size pub start
  obtain ⟨pos, bound⟩ := seq.bounds
  obtain ⟨u, v, back⟩ := args.finish (flags := flags) size pos bound
  have saved := h.returnState (v := first) seq pub frame
  have ptr : s.regs 18 = 0x4900 := h.lock.witness
  rw [ptr] at view
  have before : WitnessView permissions first.mem 0x4900 empty := by
    refine ⟨view.1, view.2.1, ?_⟩
    rw [entry.mem, KeyHash.sigMemory_read _ (away (by decide)) (away (by decide)),
      KeyHash.sigMemory_read (a := 0x4900 + 8) _ (away (by decide)) (away (by decide))]
    exact view.2.2
  have reads : KeyHash.FullReads first.mem u.mem :=
    fun a n gap _ => back.frame a n (gap.storeField 1056 576 (by decide))
  obtain ⟨caller, witness⟩ := saved.onResult bound before reads back.helper
  refine ⟨v, ⟨first, u, entry, args, back⟩,
    back.resumeAt (dst := lockingFrame flags s v) entry rfl rfl ?_, caller, witness⟩
  intro r prior
  exact ⟨prior.1, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
