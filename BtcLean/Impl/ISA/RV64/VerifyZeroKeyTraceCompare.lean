import BtcLean.Impl.ISA.RV64.VerifyZeroKeyTracePublish

/-!
  # One RV64 trace through the EQUALVERIFY branch

  The comparison service sees the two published twenty-byte operands.
  The Boolean store allocates one byte only on the matching path.

  Checked claims:
  * Both operands are released on the checked path after memcmp.
  * Execution from the hash entry reaches either decision through
    one sequence of checked intervals and service replies.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (permissions)
open VerifyWitness (fill sp)
open Verify

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {s t u v w z out call back result : State} {sig hash xs : List UInt8}
  {signature : Script.Token} {flags : Script.Flags}

/-- A verified sized delete also uses the common response function. -/
theorem ZeroKeyTrace.operand {buf link : Word} {n : Nat}
    (h : KeyHash.DeleteAt buf n link s t) : ZeroKeyTrace s t := by
  obtain ⟨_, run, pc, _, _, _, _, _, _, _, _, _, reply, _⟩ := h
  exact .trans (.block run) (.pool (.inr (.inl pc))
    (zeroKeyReply_of_pc (by rw [pc]; decide) reply))

/-- The comparison releases both operands through the same pool. -/
theorem ZeroKeyTrace.pair {array : Word} (h : KeyHash.PairRemoved array s t) :
    ZeroKeyTrace s t := by
  obtain ⟨_, first, second⟩ := h.1
  exact .trans (.operand first) (.operand second)

/-- A true Boolean requests one byte at the original allocation link.
A false Boolean advances without invoking the allocator. -/
theorem ZeroKeyTrace.boolean {keep : Word → Prop} {bit : Bool}
    (h : KeyHash.BooleanReady keep bit s t) : ZeroKeyTrace s t := by
  have path := h.1
  split at path
  · obtain ⟨_, run, pc, _, _, link, _, _, _, reply, _⟩ := path
    exact .trans (.block run) (.pool (.inl pc) (zeroKeyReply_of_link (by rw [link]; decide) reply))
  exact .block path

/-- Both comparison outcomes follow the original checked store
and branch after releasing the two operands. -/
theorem ZeroKeyTrace.decided {ptr address array : Word} {key : List UInt8}
    (h : KeyHash.Decided hash xs key ptr address array s t) : ZeroKeyTrace s t := by
  obtain ⟨_, filled, last⟩ := h.1
  obtain ⟨_, prepared, data⟩ := filled.1
  obtain ⟨_, choice, ready⟩ := prepared.2.1
  exact .trans (.block choice.1) (.trans (.boolean ready) (.block (data.trans last)))

/-- The checked digest, comparison, deletion and Boolean tests share
one trace from the original hash entry to the selected branch. -/
theorem ZeroKeyReachedDecision.trace
    (h : ZeroKeyReachedDecision flags sig hash signature s t u v) : ZeroKeyTrace t v := by
  obtain ⟨_, _, _, _, _, _, digest, push, enter, request, reply, leave, _, pair, _, branch⟩ := h
  have compare := ZeroKeyTrace.service (.compare request.1 reply)
  exact .trans digest.trace (.trans push.trace (.trans (.block enter)
    (.trans compare (.trans (.block leave) (.trans (.pair pair) (.decided branch))))))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
