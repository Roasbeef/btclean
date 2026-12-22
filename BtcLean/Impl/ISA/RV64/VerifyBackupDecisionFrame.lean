import BtcLean.Impl.ISA.RV64.VerifyBackupRemoved
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionFrame

/-!
  # The caller at the flagged RV64 EQUALVERIFY branch

  The active array lives above the original caller and below the
  saved copy. Only its third slot is reused for the Boolean.
  The optional one-byte payload uses a different pool.

  Checked claims:
  * Neither stack publication changes the saved interpreter registers.
  * The verifier arguments and saved stack remain readable.
  * The actual locking registers reach both branch destinations.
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

open Eval.Payload.Sequence (Registers)

omit supplied in
/-- The active heap slots between the low caller and the saved
stack are disjoint from either part of the live range. -/
theorem awayFromLock {a p : Word} {n k : Nat}
    (span : Span lockLive a n)
    (interval : 0x4000000 ≤ p.toNat ∧ p.toNat + k ≤ 0x4300000) :
    DisjointRead p k a n := by
  intro j hj
  by_contra! h
  have bounds := SequencePool.region (by omega : p.toNat + k ≤ 2 ^ 64) h
  rcases span.2 j hj with low | saved
  · have := VerifySequenceFixture.bounded _ low
    omega
  · have := backupRegion saved
    omega

/-- The saved words and external reads survive the Boolean stores
and test, including the one-byte allocation on equality. -/
theorem decisionKept (run : Decided hash left right ptr address array u v) :
    LockKept u.mem v.mem := by
  constructor
  · have same : KeyHash.PreservesCaller u.mem v.mem := by
      intro a fit low gap
      apply run.read <;> exact KeyHash.callerAway fit low gap (by decide)
    intro off lo hi
    apply same <;> rw [BitVec.toNat_add, show (child sp).toNat = 0x7660 by decide] <;> omega
  intro a n span _ stack hdr
  apply run.read
  · exact (hdr.flip.field 8 8 (by decide)).flip
  · exact awayFromLock span (by decide)
  · exact (stack.flip.field 120 8 (by decide)).flip
  · exact awayFromLock span (by decide)

/-- The original locking arguments and the saved caller survive
at the end of the branch, with position three still charged. -/
theorem decisionCaller
    (pair : AfterPair hash left right ptr address array u (lockingFrame flags s w))
    (run : Decided hash left right ptr address array u v) :
    s.regs 10 = sp + 56 ∧ s.regs 11 = 0x3000 ∧ LockKept w.mem v.mem ∧
      Registers s.regs (child sp) (0x10000 + 25) 3 v.regs := by
  have loop := run.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, state⟩ := pair
  have before := state.preserved (t := ⟨v.pc, v.regs, u.mem⟩) rfl loop
  obtain ⟨r, dst, obj, saved, regs⟩ := before.caller
  have eq : r = s.regs := saved.1
  rw [eq] at dst obj regs
  exact ⟨dst, obj, saved.2.trans (decisionKept (u := u) run), regs⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
