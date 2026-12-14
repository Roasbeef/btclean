import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertWrite

/-!
  # The RV64 prevector insertion return

  The nested guard and caller saves are disjoint from the inline
  payload and count fields. The compressed return must retire.

  Checked claims:
  * Writing a byte keeps all saved words intact.
  * The guard check and return restore all nonvolatile registers.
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

variable {q : Nat → Word} {heap : Memory}

/-- Updating the inline object preserves the nested return state. -/
theorem InsertSaved.after (h : InsertSaved r m) (frame : Framed m heap pushObject 32) :
    InsertSaved r heap := by
  unfold Framed at frame
  simpa (disch := exact away (by decide)) only [InsertSaved, frame] using h

/-- The checked epilogue compares the saved guard to the live one, reloads
the original register values and returns to the incoming even link. -/
theorem insertReturn (mapped : Text.Mapped coreRV64PrevectorInsertBase coreRV64PrevectorInsert m)
    (ex : TextAccess permissions coreRV64PrevectorInsertBase coreRV64PrevectorInsert.size)
    (kept : InsertLive r q) (saved : InsertSaved r m)
    (top : r 2 = builderFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64PrevectorInsertBase + 90, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64PrevectorInsertBase coreRV64PrevectorInsert.size) :=
    Need.some.mpr ex
  obtain ⟨link, s0, s1, s2, s3, s4, stored⟩ := saved
  obtain ⟨stack, _, _, ptr, high⟩ := kept
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [stack, ptr]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stored, guard, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  iterate 6 refine ⟨access (by decide), ?_⟩
  rw [link, even, s0, s1, s2, s3, s4]
  exact ⟨rfl, ⟨rfl, top.symm, high 3 (by decide), high 4 (by decide), rfl, rfl, rfl, rfl, rfl,
    high 21 (by decide), high 22 (by decide), high 23 (by decide), high 24 (by decide),
    high 25 (by decide), high 26 (by decide), high 27 (by decide)⟩, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
