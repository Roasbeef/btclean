import BtcLean.Impl.ISA.RV64.VerifyBackupCompare
import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualPairStack
import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanDecision

/-!
  # Removing the two compared items in the flagged RV64 verifier

  EQUALVERIFY calls the deallocator twice. The calls change the end
  of the active stack. The saved stack and caller are still needed
  after the interpreter returns.

  Checked claims:
  * Changing just the stack end preserves the saved caller.
  * Releasing the literal and digest retains the actual locking frame.
  * Both comparison outcomes reach their linked Boolean branches.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

omit supplied in
/-- A write to the end pointer preserves the locking caller's saved reads. -/
theorem LockKept.stackEnd (change : Framed m heap (sp + 64) 8) : LockKept m heap := by
  constructor
  · have gap : DisjointRead (sp + 64) 8 (child sp) 1744 := away (by decide)
    intro off _ hi
    simpa [word] using change _ _ (gap.field off.toNat 8 hi)
  intro a n _ _ _ hdr
  exact change _ _ (hdr.flip.field 8 8 (by decide)).flip

/-- After removing the operands, the same live frame still describes
the earlier caller and the saved copy, for either comparison result. -/
theorem remove (seen : Compared hash left right ptr address array result (lockingFrame flags s w))
    (size : hash.length = 20) :
    ∃ u, PairRemoved array result u ∧
      AfterPair hash left right ptr address array u (lockingFrame flags s w) := by
  obtain ⟨u, run⟩ := seen.remove size
  have frame : Framed result.mem u.mem (sp + 64) 8 :=
    run.2.2.2.2.symm ▸ KeyHash.poppedFrame
  exact ⟨u, run, run.afterWith seen fun _ prior =>
    ⟨prior.1, prior.2.trans (LockKept.stackEnd frame)⟩⟩

/-- The digest history supplies the free Boolean storage. Every comparison
result reaches the branch that tests the published Boolean. -/
theorem decidePair
    (seen : Compared hash left right ptr address array result (lockingFrame flags s w))
    (origin : HandlerHistory sig hash left right ptr address array fresh out)
    (size : hash.length = 20) (sa : left.length ≤ 520) (kb : right.length ≤ 520) :
    ∃ u v, PairRemoved array result u ∧
      AfterPair hash left right ptr address array u (lockingFrame flags s w) ∧
      Decided hash left right ptr address array u v := by
  obtain ⟨u, deleted, pair⟩ := remove seen size
  obtain ⟨_, prepared⟩ := pair.prepareFrom origin size sa kb
  obtain ⟨_, filled⟩ := prepared.fill pair size
  obtain ⟨v, branch⟩ := filled.branch pair size
  exact ⟨u, v, deleted, pair, branch⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
