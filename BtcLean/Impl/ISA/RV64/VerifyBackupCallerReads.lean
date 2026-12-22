import BtcLean.Impl.ISA.RV64.VerifyBackupCommitFrame
import BtcLean.Impl.ISA.RV64.VerifyBackupObserved

/-!
  # Input reads after the RV64 commitment and comparison

  The verifier's flag selector and the selected witness header
  are separate from the interpreter scratch. The saved checker
  may read the transaction image above the static code.

  Checked claims:
  * Every protected caller read still returns the same bytes.
  * The saved bit, witness emptiness and transaction image survive.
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

/-- Low bytes outside the verifier frames keep their original values. -/
theorem LockKept.external (h : LockKept m heap)
    (fit : a.toNat + n ≤ 0x4000000) (side : a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat) :
    readLE heap a n = readLE m a n := by
  have gap {p : Word} {len : Nat} (span : 0x7000 ≤ p.toNat ∧ p.toNat + len ≤ 0x8000) :
      DisjointRead p len a n := away (by omega)
  exact h.outside ((VerifySequenceFixture.keptRegion fit).mono moreLive)
    (gap (by decide)) (gap (by decide)) (gap (by decide))

/-- The selector at verifier stack offset eight is unchanged. -/
theorem LockKept.bit (h : LockKept m heap) :
    readLE heap (sp + 8) 8 = readLE m (sp + 8) 8 :=
  h.outside ((kept (by decide)).mono moreLive)
    (away (by decide)) (away (by decide)) (away (by decide))

/-- The new memory still contains both selected witness cursors. -/
theorem LockKept.witness {empty : Bool} (h : LockKept m heap)
    (addr : a = 0x4900) (view : WitnessView permissions m a empty) :
    WitnessView permissions heap a empty := by
  subst a
  refine ⟨view.1, view.2.1, ?_⟩
  rw [h.external (a := 0x4900) (n := 8) (by decide) (by decide),
    h.external (a := 0x4900 + 8) (n := 8) (by decide) (by decide)]
  exact view.2.2

/-- The verifier's transaction and checker bytes are still present. -/
theorem LockKept.transaction (h : LockKept m heap) : Tokenizer.Keeps Core.Legacy.region m heap := by
  intro a ha
  unfold Core.Legacy.region at ha
  have same := h.external (a := a) (n := 1) (by omega) (by omega)
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same
end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
