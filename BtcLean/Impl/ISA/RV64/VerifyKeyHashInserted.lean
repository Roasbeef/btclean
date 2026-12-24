import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertReturn

/-!
  # A single inline header insertion in RV64 Core

  The one service call shifts an empty suffix at the end iterator.
  The checked prologue and epilogue reserve and restore a private frame.

  Checked claims:
  * The empty and one-byte insertions return to the actual incoming link.
  * The only object writes are one size word and one appended byte.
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

variable {sig script hash signature key : List UInt8} {ptr address array fresh : Word}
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

variable {k : Word}

/-- The nested insertion starts at the checked call site, includes one
empty suffix move, and retires an actual return to the builder. -/
structure Inserted (k : Word) (z y : State) : Prop where
  /-- The only service is the resolved zero-count memmove. -/
  path : ∃ back, ZeroMove (coreRV64PrevectorInsertBase + 76) insertFrame
    (pushObject + k) (pushObject + k + 1) z back ∧ Returns permissions back (· = y)
  /-- The machine returns to the saved link with all nonvolatile registers. -/
  back : y.pc = z.regs 1 ∧ GetOp.Restored z.regs y.regs
  /-- The frame saves, new length and single new payload byte are the only writes. -/
  mem : y.mem = insertWrite (insertSave z.mem z.regs) (z.regs 12) k
  /-- The input script had zero or one byte. -/
  small : k = 0 ∨ k = 1
  /-- The byte reference was separate from the prevector and saved words. -/
  source : InsertByte (z.regs 12)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A trace to the zero-count service and its concrete reply preserve
the static image used by the continuation. -/
theorem ZeroMove.image {link top src dst : Word} (h : ZeroMove link top src dst z y)
    (image : ScriptImage script z.mem) : ScriptImage script y.mem := by
  obtain ⟨a, run, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := h
  rw [eq]
  exact image.trace run

/-- The first or second header byte follows an actual insertion call
through its linked service and guard check, for either accepted offset. -/
theorem insertInline (image : ScriptImage script z.mem) (size : script.length ≤ 10000)
    (entry : z.pc = coreRV64PrevectorInsertBase) (even : z.regs 1 &&& ~~~1 = z.regs 1)
    (top : z.regs 2 = builderFrame) (dst : z.regs 10 = pushObject)
    (endAt : z.regs 11 = pushObject + k) (small : k = 0 ∨ k = 1)
    (count : readLE z.mem (pushObject + 28) 4 = k) (byte : InsertByte (z.regs 12))
    (cell : readLE z.mem 0xd04a98 8 = 0x6028) (guard : readLE z.mem 0x6028 8 = 0xc0ffee) :
    ∃ y, Inserted k z y := by
  obtain ⟨back, moved, pc, held, cursor, saved⟩ :=
    shiftInline image size entry top dst endAt small count cell guard
  have code := (moved.image image).mapped size
    (imageIndex coreRV64PrevectorInsertBase) rfl (by decide +kernel)
  have exec := executable .prevectorInsert (by decide +kernel)
  have frame : Framed z.mem back.mem insertFrame 64 := saved.symm ▸ insertSave_frame _ _
  have len := (frame (pushObject + 28) 4 (away (by decide))).trans count
  obtain ⟨v, write, exitPC, current, mem⟩ := writeInline code exec held cursor small len byte
  rw [← pc] at write
  have writes : Framed back.mem v.mem pushObject 32 := mem.symm ▸ insertWrite_frame _ _ small
  have slots : InsertSaved z.regs back.mem := saved.symm ▸ insertSave_words _ _
  have guardAt : readLE v.mem 0x6028 8 = 0xc0ffee :=
    (writes _ _ (away (by decide))).trans ((frame _ _ (away (by decide))).trans guard)
  have finish := insertReturn (write.mapped code exec.2) exec current
    (slots.after writes) top even guardAt
  rw [← exitPC] at finish
  obtain ⟨pre, y, steps, ret, last, link, regs, heap⟩ := Returns.prepend write finish
  exact ⟨y, ⟨back, moved, pre, y, steps, ret, last, rfl⟩, ⟨link, regs⟩,
    by rw [heap, mem, saved], small, byte⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
