import BtcLean.Impl.ISA.RV64.VerifyBackupCommitment

/-!
  # The saved verifier stack at later RV64 opcodes

  The reader, active vector and interpreter slots may change.
  Preserve the high save area and all external reads, including
  the optional stack, by recording their actual address ranges.

  Checked claims:
  * A reader return preserves the saved registers and external bytes.
  * Charging one opcode cannot change those reads.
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

/-- The interpreter keeps its callee saves and all live bytes
outside the temporary reader, interpreter frame and main header. -/
structure LockKept (m heap : Memory) : Prop where
  /-- The interpreter restores its return values from this range. -/
  inner : Verify.Keeps (child sp) 1624 1744 m heap
  /-- The verifier's saved arguments and optional copy remain readable. -/
  outside : ∀ {a : Word} {n : Nat}, Span lockLive a n →
    DisjointRead (child sp + -112) 112 a n → DisjointRead (child sp) 1744 a n →
    DisjointRead (sp + 56) 24 a n → readLE heap a n = readLE m a n

/-- Consecutive preservation proofs compose on the same intervals. -/
theorem LockKept.trans (one : LockKept m heap) (two : LockKept heap next) :
    LockKept m next :=
  ⟨one.inner.trans two.inner, fun span low high hdr =>
    (two.outside span low high hdr).trans (one.outside span low high hdr)⟩

/-- A token read can only overwrite its scratch and result slots. -/
theorem LockKept.read {guard : Word → Prop} (sub : ∀ p, lockLive p → guard p)
    (run : Kept guard (child sp) m heap) : LockKept m heap := by
  have frame : Span guard (child sp) 1744 :=
    ((kept (by decide)).mono moreLive).mono sub
  refine ⟨fun off lo hi => run.slot frame off hi (by omega) (by omega), ?_⟩
  intro a n span low high _
  exact run.external (span.mono sub) low high

/-- The opcode charge changes only the counter at offset 72. -/
theorem LockKept.charge (m : Memory) (count : Nat) :
    LockKept m (Eval.charged m (child sp) count) := by
  constructor
  · intro off lo hi
    apply DisjointRead.read_field
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    change 8 ≤ (2 ^ 64 - 72 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  intro a n _ _ frame _
  exact (frame.flip.field 72 8 (by decide)).flip.read_store ..
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
