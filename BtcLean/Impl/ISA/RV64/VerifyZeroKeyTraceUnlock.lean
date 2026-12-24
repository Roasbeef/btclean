import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTracePool

/-!
  # The finite verifier prefix before the empty public key is copied

  Checked claims:
  * The signature path traces allocation, optional bulk copy and reader release.
  * A first null item requires only header storage.
  * Both paths start at VerifyScript entry and return from the same EvalScript call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (sp)
open VerifySequenceFixture (live)
open Verify
open Eval.Payload.Sequence (Edge Point Reached)
open SequencePool (headers payload reader)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t : State} {xs sig pk : List UInt8} {signature : Script.Token} {flags : Script.Flags}

omit supplied in
private theorem noMore {a b : Point}
    (h : Relation.ReflTransGen
      (Edge permissions live zeroKeyReply coreRV64EvalScriptBase 0x5300 (child sp)) a b) :
    b = a ∨ a.items.length < b.items.length := by
  induction h with
  | refl => exact .inl rfl
  | @tail a b _ step ih =>
    obtain ⟨_, _, _, _, _, _, _, equal, _⟩ := step
    right
    rw [equal, List.length_append, List.length_singleton]
    rcases ih with rfl | lt <;> omega

private theorem first
    (h : Reached permissions live zeroKeyReply coreRV64EvalScriptBase 0x5300 (child sp) s
      [(payload 0, xs)] (headers 1) 1 (reader xs.length) xs.length t) : ZeroKeyTrace s t := by
  obtain ⟨_, _, _, _, _, _, _, read, insert, next, tail⟩ := h
  have eq := (noMore tail).resolve_right (by simp)
  have last := congrArg Point.state eq
  dsimp only at last
  subst t
  obtain ⟨_, _, ⟨_, ⟨_, header, data⟩, copy⟩, trace, _, step⟩ := insert
  refine .trans (.alloc read) (.trans (.alloc header) (.trans (.alloc data)
    (.trans ?_ (.block ((trace.tail step).trans next)))))
  unfold StackCopy.ViaCopy at copy
  split at copy
  · exact .block copy
  exact .move copy

/-- The dispatch and the growth helper execute on one path through
the null insertion, under the common allocator. -/
theorem EmptyPushReplay.trace {keep : Word → Prop} (h : EmptyPushReplay keep s t) :
    ZeroKeyTrace s t := by
  obtain ⟨_, _, run, _, growth, after⟩ := h
  exact .trans (.block run) (.trans (.grow growth) (.block after))

/-- Both unlocking items execute on a single path. The reader is
released only when the signature required a nonempty buffer. -/
theorem UnlockReplay.trace (h : UnlockReplay xs s t) : ZeroKeyTrace s t := by
  unfold UnlockReplay at h
  split at h
  · obtain ⟨_, _, alloc, _, read, _, push, _⟩ := h
    exact .trans (.alloc alloc) (.trans (.block read) push.trace)
  obtain ⟨_, _, _, one, _, ⟨_, run, _, read⟩, _, push, _, ⟨_, req, reply, _⟩⟩ := h
  rw [Eval.Payload.SecondPath, ite_eq_left (Nat.zero_le _)] at read
  obtain ⟨_, _, _, after, _, step⟩ := read
  exact .trans (first one) (.trans (.block (run.trans (after.tail step))) (.trans push.trace
    (.trans (.block req.1) (.pool (.inr (.inl req.2.1)) reply))))

/-- The actual verifier entry reaches the interpreter's return
instruction and steps back to its own continuation. -/
theorem ZeroKeyUnlocked.trace (h : ZeroKeyUnlocked flags sig pk signature t) :
    ZeroKeyTrace ⟨coreRV64VerifyScriptBase, registers flags, memory sig pk⟩ t := by
  obtain ⟨_, _, _, init, _, path, run, _, step⟩ := h.replay
  exact .trans (.fills init) (.trans path.trace (.block (run.tail step)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
