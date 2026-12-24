import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceUnlock

/-!
  # Continuing the RV64 trace to the empty-key HASH160 handler

  Checked claims:
  * The P2SH branch copies the saved pair using the same allocator.
  * The common locking path reaches HASH160 through the actual DUP helper.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t : State} {xs sig pk hash : List UInt8} {signature : Script.Token} {flags : Script.Flags}

/-- The saved array and any nonempty signature are allocated
before the checked null-key iteration. -/
theorem BackupReplay.trace (h : BackupReplay xs s t) : ZeroKeyTrace s t := by
  obtain ⟨_, _, _, arr, copy, _, run, last⟩ := h
  refine .trans (.alloc arr) (.trans ?_ (.block (run.trans last)))
  split at copy
  · exact .block copy
  obtain ⟨_, alloc, move⟩ := copy
  refine .trans (.alloc alloc) ?_
  unfold Verify.ViaElement at move
  split at move
  · exact .block move
  obtain ⟨_, transfer, after⟩ := move
  exact .trans (.move transfer) (.block after)

/-- The original caller reaches the locking interpreter through
the selected backup branch with a single service. -/
theorem ZeroKeyLockCall.trace (h : ZeroKeyLockCall flags sig pk signature t) :
    ZeroKeyTrace ⟨coreRV64VerifyScriptBase, registers flags, memory sig pk⟩ t := by
  obtain ⟨a, b, unlocked, path, run⟩ := h.replay
  refine .trans unlocked.trace (.trans ?_ (.fills run))
  split at path
  · exact path.trace
  subst b
  exact .block .refl

/-- The checked null duplicate and HASH160 dispatch follow the
same locking entry and the original VerifyScript invocation. -/
theorem ZeroKeyHashEntry.trace (h : ZeroKeyHashEntry flags sig hash signature s t) :
    ZeroKeyTrace ⟨coreRV64VerifyScriptBase, registers flags,
      memory sig (118 :: 169 :: 20 :: (hash ++ [136, 172]))⟩ t := by
  obtain ⟨_, _, _, _, _, start, run, growth, back, last⟩ := h.replay
  exact .trans h.lock.trace (.trans (.block (start.trans run))
    (.trans (.grow growth) (.block (back.trans last))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
