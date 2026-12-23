import BtcLean.Impl.ISA.RV64.VerifyZeroKeyService

/-!
  # An explicit allocator for both verifier stacks on RV64

  The digest site uses the corrected private count. When the original
  sequence service has no answer the saved-stack service still handles
  the two verifier allocation links.

  Checked claims:
  * All earlier links retain the original successful responses.
  * The digest response records slot two and preserves guest storage.
  * The next literal gets slot three under this same service.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open SequencePool (payload Reserved)
open VerifySequencePool (permissions respond respondZeroKey give index)

set_option maxRecDepth 65536

variable {s t : State} {live : Word → Prop}

/-- This single service answers the sequence, backup and digest requests. -/
def zeroKeyReply (s : State) : Option State :=
  respondZeroKey s <|> backupReply s

/-- At every other site the common service is exactly the saved-stack
extension of the original allocator. -/
theorem zeroKeyReply_other
    (other : ¬(s.pc = coreRV64OperatorNewBase ∧ s.regs 1 = coreRV64EvalScriptBase + 1912 ∧
      s.regs 10 = 20 ∧ index s.mem = 2)) :
    zeroKeyReply s = backupReply s := by
  rw [zeroKeyReply, VerifySequencePool.respondZeroKey_other other, backupReply]
  cases respond s <;> rfl

/-- A previous answer outside the digest allocation carries over
unchanged, including all of its memory effects. -/
theorem zeroKeyReply_of_link (link : s.regs 1 ≠ coreRV64EvalScriptBase + 1912)
    (answer : respond s = some t) : zeroKeyReply s = some t := by
  rw [zeroKeyReply_other (fun h => link h.2.1)]
  exact reply_kept answer

/-- An existing answer at a non-allocation entry carries over. -/
theorem zeroKeyReply_of_pc (pc : s.pc ≠ coreRV64OperatorNewBase)
    (answer : respond s = some t) : zeroKeyReply s = some t := by
  rw [zeroKeyReply_other (fun h => pc h.1)]
  exact reply_kept answer

/-- If the duplicate occupied slot two already, all sites retain
the same response as in the positive-key fixture. -/
theorem zeroKeyReply_three (mark : index s.mem = 3) : zeroKeyReply s = backupReply s :=
  zeroKeyReply_other (fun h => by have := h.2.2.2; omega)

/-- A digest request with index two returns fresh slot two. The
updated private index leaves slot three next in the sequence. -/
theorem zeroKeyReply_digest (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 1912) (arg : s.regs 10 = 20)
    (mark : index s.mem = 2) (reserve : Reserved 2 live) :
    zeroKeyReply s = some (give s (payload 2) 3) ∧
      GetOp.Resumes live s (give s (payload 2) 3) ∧
      Heap.Fresh live permissions.readable permissions.writable 0 0 (payload 2) 20 ∧
      index (give s (payload 2) 3).mem = 3 := by
  obtain ⟨answer, abi, fresh, next⟩ :=
    VerifySequencePool.respondZeroKey_digest pc link arg mark reserve
  rw [zeroKeyReply, answer]
  exact ⟨rfl, abi, fresh, next⟩

/-- A literal copy at index three returns the next distinct allocation
and advances the private index once. -/
theorem zeroKeyReply_literal (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 1214)
    (mark : index s.mem = 3) :
    zeroKeyReply s = some (give s (payload 3) 4) :=
  zeroKeyReply_of_link (by rw [link]; decide)
    (VerifySequencePool.dataReply pc (.inr link) mark)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
