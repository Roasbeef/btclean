import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertEffects

/-!
  # Reads across RV64 header construction

  The builder changes the new script and two adjacent stack frames.
  The original locking script is just outside the new script.

  Checked claims:
  * The protected reads compose across both calls and ordinary stores.
  * Both input vectors and the complete locking script survive these writes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable {k : Word} {heap final : Memory}

/-- While the header stays inline, the builder writes only its own frame,
the nested 64-byte frame, and the destination prevector. -/
def BuilderReads (before after : Memory) : Prop :=
  ∀ a n, DisjointRead insertFrame 192 a n → DisjointRead pushObject 32 a n →
    readLE after a n = readLE before a n

/-- Consecutive updates in the same two regions preserve every other read. -/
theorem BuilderReads.trans (first : BuilderReads m heap) (last : BuilderReads heap final) :
    BuilderReads m final :=
  fun a n lo hi => (last a n lo hi).trans (first a n lo hi)

/-- A builder-frame write respects the two-region bound. -/
theorem builderReads_frame (frame : Framed m heap builderFrame 128) : BuilderReads m heap :=
  fun a n lo _ => frame a n (lo.storeField 64 128 (by decide))

/-- A single insertion respects the two-region bound. -/
theorem Inserted.reads (h : Inserted k z y) : BuilderReads z.mem y.mem :=
  fun _ _ lo hi => h.same (lo.storeField 0 64 (by decide)) hi

/-- Reads outside both regions still observe the original locking script. -/
theorem BuilderReads.locking (h : BuilderReads m heap)
    (src : Core.ScriptRange m (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172]))) :
    Core.ScriptRange heap (checkFrame + 56) (checkFrame + 81)
      (118 :: 169 :: 20 :: (hash ++ [136, 172])) := by
  apply src.after
  intro i hi
  have lt : i < 25 :=
    hi.trans_eq (Nat.add_left_cancel (src.span.symm.trans (by decide)))
  have low : DisjointRead insertFrame 192 (checkFrame + 56) 25 := away (by decide)
  have high : DisjointRead pushObject 32 (checkFrame + 56) 25 := away (by decide)
  have eq := h _ _ (low.field i 1 lt) (high.field i 1 lt)
  rw [readByte, readByte] at eq
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The same interpreter stack, both original input vectors and the
reader allocation are live after the builder's inline writes. -/
theorem BuilderReads.store (h : BuilderReads m heap)
    (old : Store permissions live m (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20) :
    Store permissions live heap (sp + 56) [(ptr, signature), (address, key)] array 4
      (reader 20) 20 := by
  have low : DisjointRead insertFrame 192 (sp + 56) 24 := away (by decide)
  have high : DisjointRead pushObject 32 (sp + 56) 24 := away (by decide)
  exact ⟨old.pos, old.fits, old.header.after fun i hi => h _ _
    (low.field i 8 hi) (high.field i 8 hi), old.afterReads fun _ _ _ sep =>
    h _ _ (sep _ _ (kept (by decide))) (sep _ _ (kept (by decide))), old.reader⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
