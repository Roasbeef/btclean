import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteDecision
import BtcLean.Impl.ISA.RV64.GetOpNull

/-!
  # The checked call to the null-output token reader

  The iterator names a slot in the private deletion frame. The byte
  source remains in the unmodified locking script in the caller.

  Checked claims:
  * The real call passes the active iterator, exact end and opcode slot.
  * Neither output aliases the script or the reader's private frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (payToPubKeyHashScript)
open VerifySequenceFixture (readable writable)

/-- The deletion routine requests only the opcode and cursor update.
The reader receives the exact end of the inline locking script. -/
def ReaderCall (q : Nat → Word) : Prop :=
  q 1 = coreRV64FindAndDeleteBase + 308 ∧ q 2 = deleteFrame ∧
  q 10 = deleteFrame + 64 ∧ q 11 = checkFrame + 81 ∧
  q 12 = deleteFrame + 60 ∧ q 13 = 0

/-- The reader writes only its nested frame, the caller's iterator
and its opcode field. -/
def readArea : Core.Area := ⟨deleteScratch, deleteFrame + 64, deleteFrame + 60⟩

/-- The memory references in the real call match the private layout. -/
theorem ReaderCall.area (h : ReaderCall q) : GetOp.area q = readArea := by
  rw [GetOp.area, h.2.1, h.2.2.1, h.2.2.2.2.1]
  rfl

/-- The helper prepares the two references and calls the pinned
reader with null data output and an unchanged scanner state. -/
theorem readCall
    (mapped : Text.Mapped coreRV64FindAndDeleteBase coreRV64FindAndDelete m)
    (ex : TextAccess permissions coreRV64FindAndDeleteBase coreRV64FindAndDelete.size)
    (regs : Remaining r q idx len removed)
    (count : readLE m (checkFrame + 84) 4 = 25)
    (iter : readLE m (deleteFrame + 0) 8 = deleteFrame + 64) :
    CheckedArrives permissions ⟨coreRV64FindAndDeleteBase + 282, q, m⟩ (fun t =>
      t.pc = coreRV64GetOpBase ∧ ReaderCall t.regs ∧ Remaining r t.regs idx len removed ∧
      t.mem = m) := by
  obtain ⟨⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, old, stop, op⟩, rem, low⟩ := regs
  rv_window mapped ex
  rw [obj]
  erw [count]
  refine ⟨access (by decide), ?_⟩
  rw [cap, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [top, obj]
  erw [iter]
  exact ⟨access (by decide), _, .refl, rfl, ⟨rfl, top, rfl, rfl, op, rfl⟩,
    ⟨⟨⟨top, gp, tp, pat, obj⟩, pos, found, cap, old, stop, op⟩, rem, low⟩, rfl⟩

/-- The iterator and opcode outputs do not overlap each other, the
112-byte reader frame or any byte of the 25-byte locking program. -/
theorem readArea_fields :
    DisjointRead readArea.sp 112 readArea.iter 8 ∧ DisjointRead readArea.sp 112 readArea.dst 4 ∧
    Apart readArea.iter readArea.dst 4 ∧ readArea.Clear 112 (lockAt 0) 25 :=
  ⟨away (by decide), away (by decide), away (by decide),
    away (by decide), away (by decide), away (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
