import BtcLean.Impl.ISA.RV64.VerifyKeyHashBuilderReads

/-!
  # Returning with the first signature byte on RV64

  The byte passed by reference must appear in the destination, while
  the locking code and the two unlocking pushes retain their values.

  Checked claims:
  * The insertion returns at the actual length-specific continuation.
  * The single byte equals the first byte of the independent encoding.
  * The original locking script and both payloads remain readable.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first header byte and the live RV64 builder state after the
nested prevector insertion has actually returned. -/
structure AtMarker (hash signature key : List UInt8) (ptr address array : Word)
    (b z y : State) : Prop where
  /-- The insertion moved the empty suffix and retired a checked return. -/
  inserted : Inserted 0 z y
  /-- The original length determined the continuation. -/
  pc : y.pc = markerLink signature.length
  /-- The inline object now holds one byte. -/
  count : readLE y.mem (pushObject + 28) 4 = 1
  /-- That byte is the actual first byte of the independent signature push. -/
  head : (Script.pushEncoding signature).head? = some (UInt8.ofBitVec (y.mem pushObject))
  /-- The builder still holds both vector addresses and the guard pointer. -/
  regs : BuildLive b.regs array y.regs
  /-- The caller's link, saved registers and guard remain in the builder frame. -/
  saved : BuilderSaved b.regs y.mem
  /-- The earlier script, helper frame and heap have no other writes. -/
  reads : BuilderReads b.mem y.mem
  /-- The locking script still contains all 25 bytes. -/
  code : Core.ScriptRange y.mem (checkFrame + 56) (checkFrame + 81)
    (118 :: 169 :: 20 :: (hash ++ [136, 172]))
  /-- The two supplied operands are still live, along with the reader. -/
  store : Store permissions live y.mem (sp + 56) [(ptr, signature), (address, key)] array 4
    (reader 20) 20
  /-- The checked continuation runs in the same loaded image. -/
  image : ImageAt hash y.mem

/-- The observed marker call resumes at the correct continuation with
the first canonical push byte inside the adjacent script. -/
theorem AtInsert.marker {ctx : LoopFrame}
    (h : AtInsert signature array b z)
    (call : AtSigCall hash signature key ptr address array s t ctx)
    (built : AtBuilder hash signature key ptr address array t b ctx)
    (size : hash.length = 20) : ∃ y, AtMarker hash signature key ptr address array b z y := by
  obtain ⟨_, entry, link, held, dst, pos, src, _⟩ := h.call
  have image := call.active.image.trace (built.trace.trans h.trace)
  have even : z.regs 1 &&& ~~~1 = z.regs 1 := by
    rw [link, markerLink, byWidth]
    split_ifs <;> decide
  have byte : InsertByte (z.regs 12) := src.symm ▸ markerByte _
  obtain ⟨y, inserted⟩ :=
    insertInline (k := 0) image size entry even held.1 dst pos (.inl rfl)
      h.blank.2.2.2.2 byte h.guards.1 h.guards.2
  have reads := (builderReads_frame h.frame).trans inserted.reads
  refine ⟨y, inserted, inserted.back.1.trans link, inserted.count, ?_, inserted.live held,
    inserted.saved h.saved, reads, reads.locking built.code, reads.store built.store,
    inserted.image image⟩
  have placed : y.mem pushObject = z.mem (z.regs 12) := inserted.byte
  rw [placed]
  exact h.head

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
