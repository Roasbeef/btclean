import BtcLean.Impl.ISA.RV64.VerifyZeroKeyReplayUnlock

/-!
  # Replaying the saved stack and locking prefix on one RV64 pool

  Checked claims:
  * The selected backup branch receives identical service answers.
  * Both paths issue the original locking call after the same two fills.
  * DUP grows the same array before HASH160 dispatch.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifySequencePool (permissions)
open VerifyWitness (sp fill)
open Verify
open Eval.Payload.Initial (zeroKeyItems)
open SequencePool (headers payload)

set_option maxRecDepth 65536

variable {s t : State} {xs sig pk hash : List UInt8} {signature : Script.Token}
  {flags : Script.Flags}

/-- Copying the first slot uses a payload allocation exactly for a
nonempty signature. The last slot is copied by the checked null branch. -/
def BackupReplay (xs : List UInt8) (s t : State) : Prop :=
  let alloc := Eval.Numeric.ViaNew permissions (fun _ => True) zeroKeyReply coreRV64OperatorNewBase
  let base := coreRV64VerifyScriptBase
  ∃ first second copied, alloc (base + 748) sp 48 backup s first ∧
    (if xs = [] then CheckedTrace permissions first second
     else ∃ u, alloc (base + 772) sp (word xs.length) (buffer backup) first u ∧
       ViaElement permissions zeroKeyReply base 0x5300 sp (payload 0) (buffer backup)
         xs.length u second) ∧
    second.pc = base + 834 ∧ CheckedTrace permissions second copied ∧
    CheckedTrace permissions copied t

/-- The verifier's two extra allocation sites and the optional
bulk transfer still receive their saved-stack responses. -/
theorem replayBackup (h : ViaZeroKeyBackup xs s t) : BackupReplay xs s t := by
  obtain ⟨first, copied, alloc, ⟨second, run, pc, path⟩, rest⟩ := h
  refine ⟨first, second, copied, replayNew alloc (by decide) (fun _ _ h => h),
    ?_, pc, path, rest⟩
  unfold ViaSignatureCopy at run
  split at run <;> rename_i branch
  · rw [ite_eq_left branch]
    exact run
  rw [ite_eq_right branch]
  obtain ⟨u, header, element⟩ := run
  refine ⟨u, replayNew header (by decide) (fun _ _ h => h), ?_⟩
  unfold ViaElement at element ⊢
  split at element <;> rename_i one
  · rw [ite_eq_left one]
    exact element
  rw [ite_eq_right one]
  obtain ⟨back, move, trace⟩ := element
  exact ⟨back, replayMove move (fun _ _ h => h), trace⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both selector settings enter the locking script with the same
verified unlocking return and original service states. -/
theorem ZeroKeyLockCall.replay (h : ZeroKeyLockCall flags sig pk signature t) :
    ∃ s u, ZeroKeyUnlocked flags sig pk signature s ∧
      (if flags.p2sh then BackupReplay signature.data s u else s = u) ∧
      Memset.Via permissions fill zeroKeyReply [sp + 345, sp + 386] u t := by
  obtain ⟨s, unlocked, run⟩ := h.path
  unfold ViaZeroKeyLock at run
  split at run <;> rename_i branch
  · obtain ⟨u, backup, fills⟩ := run
    exact ⟨s, u, unlocked, by rw [ite_eq_left branch]; exact replayBackup backup,
      replayFills fills⟩
  exact ⟨s, s, unlocked, by rw [ite_eq_right branch], replayFills run⟩

/-- The new allocator preserves the very same locking entry, growth
call, return and dispatch states of the original run. -/
theorem ZeroKeyHashEntry.replay (h : ZeroKeyHashEntry flags sig hash signature s t) :
    ∃ v call back w, ZeroKeyDuplicated s hash signature w ∧
      CheckedTrace permissions s v ∧ CheckedTrace permissions v call ∧
      StackCopy.NullGrowth permissions (StackItems.withItems lockLive (zeroKeyItems signature.data))
        zeroKeyReply (coreRV64EvalScriptBase + -0x4b752) (child sp + -112)
        (headers 2) (headers 4) 2 call back ∧
      CheckedTrace permissions back w ∧ CheckedTrace permissions w t := by
  obtain ⟨w, dup, after⟩ := h.path
  obtain ⟨v, first, call, back, before, growth, rest⟩ := dup.path
  exact ⟨v, call, back, w, dup, first, before, replayNullGrowth growth, rest, after⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
