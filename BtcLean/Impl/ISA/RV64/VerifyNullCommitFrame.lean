import BtcLean.Impl.ISA.RV64.VerifyBackupCommitFrame
import BtcLean.Impl.ISA.RV64.VerifyNullCommitment

/-!
  # The interpreter frame after the commitment push

  Checked claims:
  * Both buffers and the saved vector selector retain their values across the push.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {m heap : Memory} {s t : State} {a : Word} {n : Nat}
open VerifySequenceFixture (live)
open VerifyWitness (low away)
open BtcLean.Script (Flags)
variable {flags : Flags} {array : Word}
open VerifySequenceFixture (regs)
variable {hash : List UInt8}
variable {u w : State} {fresh : Word}
variable {z out : State}
open Eval.Payload.Sequence (duringSpan retainedSpan)
variable {right : List UInt8}

/-- Both operations preserve the verifier frame and reserved bytes
outside the live stack header. -/
theorem NullCommitted.kept (run : NullCommitted flags hash right array fresh s t out w z) :
    LockKept w.mem z.mem := by
  obtain ⟨_, _, _, _, _, _, _, _, dst, _, regs, _⟩ := run.published.path
  obtain ⟨u, literal, placed⟩ := run.path
  have read := literal.2.2.2.1
  rw [regs.1.1] at read
  have top := (literal.registers regs).1.1
  have head := (literal.registers regs).1.2.2.2.1.trans dst
  have result := placed.2.2.2.2
  have frame := result.frame
  rw [top] at frame
  apply (LockKept.read (fun _ h => .inl (.inl h)) read).trans
  constructor
  · intro off _ hi
    simpa [word] using frame off.toNat 8 hi
  intro a n span low _ hdr
  have cell := result.kept
  rw [head] at cell
  exact cell a n (duringSpan (retainedSpan span) low) (hdr.flip.field 8 8 (by decide)).flip

/-- Protecting the caller and the extra stack region preserves the
saved array, key bytes and the empty alternative. -/
theorem LockKept.savedNull (run : LockKept m heap) (pair : SavedNullPair flags m right)
    (size : right.length ≤ 520) :
    SavedNullPair flags heap right := by
  apply pair.after size
  · have head : Span lockLive (sp + 80) 24 :=
      (VerifySequenceFixture.kept (by decide)).mono moreLive
    intro i n fit
    exact run.outside (head.field i n fit)
      ((away (by decide)).field i n fit) ((away (by decide)).field i n fit)
      ((away (by decide)).field i n fit)
  intro i n fit
  have region : Span lockLive backup 3072 := StackItems.regionSpan live (by decide)
  exact run.outside (region.field i n fit) ((away (by decide)).field i n fit)
    ((away (by decide)).field i n fit) ((away (by decide)).field i n fit)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
