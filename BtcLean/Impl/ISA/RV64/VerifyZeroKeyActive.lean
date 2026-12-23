import BtcLean.Impl.ISA.RV64.VerifyBackupActive
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyCommitFrame
import BtcLean.Impl.ISA.RV64.VerifyVectorActive

/-!
  # The four active entries for EQUALVERIFY

  Checked claims:
  * Dispatch sees the same script, flags and stack with a null key header.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {r : Nat → Word} {s t : State}
open VerifyWitness (away)
open BtcLean.Script (Flags)
variable {sig : List UInt8} {flags : Flags}
open SequencePool (headers payload)
variable {count : Nat}
open VerifySequenceFixture (regs)
variable {hash : List UInt8}
variable {u w : State}
variable {z y out : State}
open KeyHash (EmptyHistory)
open Eval.Payload.Sequence (protectSpan)
variable {right : List UInt8}
open KeyHash (VectorActive ImageAt Controls hashItems)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The locking script and code tables agree with their initial
contents after both the reader and the spare insertion. -/
theorem ZeroKeyCommitted.image (run : ZeroKeyCommitted flags hash right s t out w z)
    (origin : EmptyHistory sig hash right [] (firstPtr right) 0 (headers 4) 0 out) :
    ImageAt hash z.mem := by
  obtain ⟨y, stack, _, _, mem, _⟩ := run.published.path
  intro p loc
  unfold KeyHash.staticByte at loc
  have span : Span lockLive p 1 := (VerifySequenceFixture.keptRegion (by omega)).mono moreLive
  have gap {q : Word} {k : Nat} (h : 0x7000 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000) :
      DisjointRead q k p 1 := away (by omega)
  have same := run.kept.outside span (gap (by decide)) (gap (by decide)) (gap (by decide))
  rw [mem] at same
  have eq := same.trans (stack.readFrom origin (by omega))
  rw [readByte, readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The two unlocking items, digest and literal reach the loop
with their actual caller, consensus word and reusable reader. -/
theorem ZeroKeyCommitted.active (run : ZeroKeyCommitted flags hash right s t out w z)
    (origin : EmptyHistory sig hash right [] (firstPtr right) 0 (headers 4) 0 out)
    (size : hash.length = 20) :
    VectorActive hash (hashItems (firstPtr right) 0 right [] hash) (headers 4) 2 2 (0x10000 + 23) z
      (lockingFrame flags s w) := by
  obtain ⟨u, literal, placed⟩ := run.path
  obtain ⟨_, _, _, _, _, ctrl, _, r, dst, obj, regs, _, caller, baseVer⟩ := run.published.path
  obtain ⟨count, _, ⟨refs, mask, depth, policy, _⟩, first, last, slots⟩ := ctrl
  have before : Controls w.mem 2 (registers flags 13) :=
    ⟨refs, mask, count, depth, policy, first, last, slots⟩
  have keptRead := literal.2.2.2.1
  have cursor := literal.2.2.2.2.2.2.1
  rw [regs.1.1] at keptRead cursor
  have width : (Script.Token.mk 20 hash).byteSize = 21 := by
    rw [Script.Token.byteSize, size]
    rfl
  rw [width] at cursor
  have middle := before.read
    (protectSpan ((VerifySequenceFixture.kept (by decide)).mono moreLive)) keptRead
  have after := literal.registers regs
  obtain ⟨_, _, hold, flag, result⟩ := placed
  obtain ⟨_, _, _, _, _, _, _, _, _, s5, _⟩ := literal.2.2.1
  have frame := result.frame
  have vec := result.reader.1
  rw [after.1.1] at frame vec
  exact ⟨run.image origin, middle.after fun i hi _ => frame i 8 (by omega),
    (hold 21 (by decide)).trans (s5.trans baseVer),
    ⟨r, dst, obj, ⟨caller.1, run.kept⟩, after.held hold flag⟩,
    (frame 208 8 (by decide)).trans cursor, ⟨_, vec⟩, run.store⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
