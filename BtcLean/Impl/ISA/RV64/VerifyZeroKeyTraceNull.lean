import BtcLean.Impl.ISA.RV64.VerifyBothNullResult
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyResultReturned
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTraceReject

/-!
  # Tracing the RV64 signature helper and its false result

  The helper's services are the zero-count moves of the script builder
  and the deletion scan. Each one is answered by the allocator that
  serves the rest of the empty-key path.

  Checked claims:
  * With two null operands, EvalChecksig runs from its entry to the
    checker's return through checked instructions and zero-count moves.
  * Publishing false, leaving EvalScript and unwinding VerifyScript use
    the same releases as the mismatch path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v out result : State} {hash xs : List UInt8} {flags : Script.Flags} {empty : Bool}

/-- A zero-count move is a checked path to memmove and one reply from the
common service. -/
theorem ZeroKeyTrace.zeroMove {link top src dst : Word}
    (h : KeyHash.ZeroMove link top src dst s t) : ZeroKeyTrace s t := by
  obtain ⟨_, run, pc, _, _, _, _, _, _, _, _, _, reply, _⟩ := h
  exact .trans (.block run) (.pool (.inr (.inr (.inr pc)))
    (zeroKeyReply_of_pc (by rw [pc]; decide) reply))

/-- Every segment of the deletion scan is checked execution or a zero-count
move, so the finite scan is one trace. -/
theorem ZeroKeyTrace.deleteSteps (h : KeyHash.DeleteSteps s t) : ZeroKeyTrace s t := by
  induction h with
  | refl => exact .block .refl
  | tail _ leg ih =>
    rcases leg with run | ⟨_, _, _, _, move⟩
    · exact .trans ih (.block run)
    exact .trans ih (.zeroMove move)

/-- The builder, the deletion scan and the checker connect the helper entry
to the checker's return for an empty key. -/
theorem ZeroKeyTrace.emptyKeySig (h : KeyHash.EmptyKeySigPath t u) : ZeroKeyTrace t u := by
  obtain ⟨_, _, ⟨_, _, _, ⟨_, _, _, first, one, second, two⟩, enter, _, scan, back, _⟩,
    steps, _, check⟩ := h
  exact .trans (.zeroMove first) (.trans (.ret one) (.trans (.zeroMove second)
    (.trans (.ret two) (.trans (.block enter) (.trans (.deleteSteps scan)
      (.trans (.ret back) (.trans (.block steps) (.ret check))))))))

/-- Only a nonempty signature needs a release before false is selected. -/
theorem ZeroKeyTrace.removal (h : KeyHash.ZeroKeyRemoval xs s t) : ZeroKeyTrace s t := by
  unfold KeyHash.ZeroKeyRemoval at h
  split at h
  · exact .block h
  obtain ⟨_, run, release⟩ := h
  exact .trans (.block run) (.operand release)

/-- From the helper return the interpreter consumes both operands, publishes
false, releases the reader and retires its return to VerifyScript. -/
theorem ZeroKeyResultExit.trace (h : ZeroKeyResultExit flags hash xs s v out empty) :
    ZeroKeyTrace v out := by
  obtain ⟨_, _, _, depth, run, _, release, ret⟩ := h.path
  obtain ⟨_, removal, steps⟩ := depth.depth.path
  exact .trans (.removal removal) (.trans (.block (steps.trans run))
    (.trans (.operand release) (.ret ret)))

/-- The saved array and any signature it owns are released exactly when the
P2SH flag is set. -/
theorem DropSavedZeroKey.trace (h : DropSavedZeroKey flags xs s t) : ZeroKeyTrace s t := by
  unfold DropSavedZeroKey at h
  split at h
  · obtain ⟨_, item, array⟩ := h
    refine .trans ?_ (.delete array)
    split at item
    · subst_vars
      exact .block .refl
    exact .delete item
  subst_vars
  exact .block .refl

/-- After reading the false item, VerifyScript destroys both stacks and
retires its final return to the original caller. -/
theorem ZeroKeyResultReturned.trace (h : ZeroKeyResultReturned flags xs out result) :
    ZeroKeyTrace out result := by
  obtain ⟨_, _, _, run, _, saved, drop, ret, _⟩ := h
  exact .trans (.block run) (.trans saved.trace (.trans (.stack drop) (.ret ret)))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
