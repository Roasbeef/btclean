import BtcLean.Impl.ISA.RV64.VerifyBackupReturnState
import BtcLean.Impl.ISA.RV64.VerifyKeyHashCheckSig

/-!
  # Preserving the selected RV64 verifier across popstack

  When the commitment matches, popstack drops the comparison result.
  Its four spills lie below the interpreter. The only write in the
  verifier is the update to the end of the active stack.

  Checked claims:
  * The five writes leave the saved caller and the optional copy intact.
  * The interpreter resumes with both unlocking items and the original flags.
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

open BtcLean.Impl.ISA.EvalImages
open KeyHash (popFrame popSave popped popSave_frame EqualSuccess)
open Core.SequencePool (headers)

omit supplied in
/-- Saving four words and removing the true item preserves the
interpreter's saved registers and the verifier's external reads. -/
theorem LockKept.pop (r : Nat → Word) (m : Memory) :
    LockKept m (popped (popSave m r) (headers 4)) := by
  have keep {a : Word} {n : Nat} (below : DisjointRead popFrame 48 a n)
      (above : DisjointRead (sp + 64) 8 a n) :
      readLE (popped (popSave m r) (headers 4)) a n = readLE m a n := by
    rw [popped, above.read_store]
    exact popSave_frame _ _ _ _ below
  constructor
  · intro off lo hi
    refine keep ?_ ?_
    · have gap : DisjointRead popFrame 48 (child sp) 1744 := away (by decide)
      simpa using gap.field off.toNat 8 hi
    · have gap : DisjointRead (sp + 64) 8 (child sp) 1744 := away (by decide)
      simpa using gap.field off.toNat 8 hi
  intro a n _ low _ hdr
  exact keep (low.flip.field 64 48 (by decide)).flip (hdr.flip.field 8 8 (by decide)).flip

/-- A matching comparison in the selected locking interpreter releases
the true byte and resumes at the depth check with the original caller. -/
theorem HashEntry.pass
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash)
    (done : DigestReturn flags signature.data key.data ptr address array fresh t out)
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (pair : AfterPair hash signature.data key.data ptr address array u (lockingFrame flags s w))
    (run : Decided hash signature.data key.data ptr address array u v) :
    ∃ y, EqualSuccess hash signature.data key.data ptr address array v y
      (lockingFrame flags s w) := by
  obtain ⟨_, _, frame, regs⟩ := decisionCaller pair run
  have caller := h.returnState (v := v) seq pub frame
  obtain ⟨a, drop, pc, _, saved, mem⟩ := run.releaseWith pair regs.1.1
    caller.cell caller.key size eq
  have active := run.activeWith pair (h.history size done) (seq.bounds signature (by simp)).2
    (seq.bounds key (by simp)).2 drop saved mem (by
      intro r old
      have keep : LockKept v.mem a.mem := mem.symm ▸ LockKept.pop v.regs v.mem
      exact ⟨old.1, old.2.trans ((decisionKept run).trans keep)⟩)
  obtain ⟨_, _, _, _, inv, _⟩ := run
  obtain ⟨y, path, dest, live⟩ := active.afterPop pc size (saved.2.trans inv)
  exact ⟨y, ⟨a, drop, path⟩, dest, live⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
