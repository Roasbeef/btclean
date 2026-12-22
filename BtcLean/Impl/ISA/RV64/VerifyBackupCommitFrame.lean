import BtcLean.Impl.ISA.RV64.VerifyBackupKept

/-!
  # Saved RV64 fields after the commitment push

  The token reader writes its header and result slots. The stack
  insertion has its own copy and end pointer. Track the remaining
  caller fields through both writes.

  Checked claims:
  * The locking interpreter keeps its register saves and caller bytes.
  * The saved stack still represents the selected pair or the empty vector.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}
open StackItems (withRegion withItems Owned)
open Eval.Payload.Sequence (protect retain)
open VerifySequencePool (access)
open SequencePool (reader payload Reserved)

variable {cap d count : Nat}

open VerifySequenceFixture (range regs)

variable {rest hash : List UInt8} {op : UInt8}

variable {u v w : State} {fresh : Word}

variable {x z y out : State} {one two three four : Memory}
open KeyHash (Writing Finalizing RipemdWriting RipemdFinalizing ripemdFinalized
  LoopData HashFrame Hashed)
open KeyHash (Stacked HandlerHistory Continued PreservesCaller)
open Eval.Payload.Sequence (during InsertHeap)
open Eval.Payload (withBuffer)
open KeyHash (Reservation Supply LiteralRead Placed)
open VerifySequencePool (index)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (duringSpan retainedSpan protectSpan)
variable {left right : List UInt8} {next : Memory}

/-- Both operations preserve the verifier frame and reserved bytes
outside the live stack header. -/
theorem Committed.kept (run : Committed flags hash left right ptr address array fresh s t out w z) :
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
saved array, both payloads and the empty alternative. -/
theorem LockKept.saved (run : LockKept m heap) (pair : SavedPair flags m left right)
    (small : left.length ≤ 520) (size : right.length ≤ 520) :
    SavedPair flags heap left right := by
  apply pair.after small size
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
