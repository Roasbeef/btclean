import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReplay

/-!
  # Replaying both unlocking reads under the RV64 digest service

  The first push ends with one occupied slot. Each subsequent checked
  edge would add another, so no extra reader call can occur in that
  prefix. The empty second read fits every existing reader capacity.

  Checked claims:
  * Both allocations and the optional bulk copy give the same first item.
  * The zero-length read and final reader release use the same states.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions respond)
open Eval.Payload
open Eval.Payload.Sequence (Edge Point Reached)

set_option maxRecDepth 65536

variable {live : Word → Prop} {s t : State} {sp ptr slot buf : Word}
  {n cap count : Nat} {items : StackItems.Items}

private theorem single {x y : Point}
    (path : Relation.ReflTransGen (Edge permissions live respond coreRV64EvalScriptBase
      0x5300 sp) x y) :
    y = x ∨ x.items.length < y.items.length := by
  induction path with
  | refl => exact .inl rfl
  | @tail a b _ step ih =>
    obtain ⟨_, _, _, _, _, _, _, same, _⟩ := step
    right
    rw [same, List.length_append, List.length_singleton]
    rcases ih with rfl | lt <;> omega

/-- The first checked iteration reaches the same one-item state
under the extended service and has no hidden extra iteration. -/
theorem replayFirst
    (path : Reached permissions live respond coreRV64EvalScriptBase 0x5300 sp s
      items slot count buf cap t) (one : items.length = 1) :
    Reached permissions live zeroKeyReply coreRV64EvalScriptBase 0x5300 sp s
      items slot count buf cap t := by
  obtain ⟨src, old, ptr, bytes, entry, copied, loop, alloc, insert, trace, edges⟩ := path
  have endEq := (single edges).resolve_right (by simp [one])
  obtain ⟨move, ret, ⟨start, ⟨first, header, data⟩, copy⟩, tail⟩ := insert
  refine ⟨src, old, ptr, bytes, entry, copied, loop,
    replayNew alloc (by decide) (fun _ _ h => reply_kept h),
    ⟨move, ret, ⟨start, ⟨first, replayNew header (by decide) (fun _ _ h => reply_kept h),
      replayNew data (by decide) (fun _ _ h => reply_kept h)⟩, ?_⟩, tail⟩, trace, ?_⟩
  · unfold StackCopy.ViaCopy at copy ⊢
    split at copy <;> rename_i branch
    · rw [ite_eq_left branch]
      exact copy
    rw [ite_eq_right branch]
    exact replayMove copy (fun _ _ h => reply_kept h)
  rw [endEq]

/-- A zero-byte read fits the existing allocation. It requires no
new allocation or release for the second token. -/
theorem replayRead
    (path : Sequence.Read permissions live respond coreRV64EvalScriptBase sp buf cap buf 0 s t) :
    Sequence.Read permissions live zeroKeyReply coreRV64EvalScriptBase sp buf cap buf 0 s t := by
  obtain ⟨call, trace, site, read⟩ := path
  refine ⟨call, trace, site, ?_⟩
  simpa only [SecondPath, ite_eq_left (Nat.zero_le cap)] using read

/-- The original sized deletion is outside the allocation site. -/
theorem replayDelete
    (path : ViaDelete permissions live respond coreRV64EvalScriptBase sp ptr n s t) :
    ViaDelete permissions live zeroKeyReply coreRV64EvalScriptBase sp ptr n s t := by
  obtain ⟨call, req, reply, abi⟩ := path
  exact ⟨call, req, zeroKeyReply_of_pc (by rw [req.2.1]; decide) reply, abi⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
