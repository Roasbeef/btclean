import BtcLean.Impl.ISA.RV64.VerifyKeyHashStacked

/-!
  # RV64 interpreter controls across both hash objects

  The crypto scratch stack ends at the caller's stack pointer.
  Bound the two receiver intervals and the intermediate digest
  separately to preserve the words between them and that stack.

  Checked claims:
  * The four locking arguments survive all hash and vector calls.
  * Both constructors, all four responses and stack replacement retain the cursor and charge.
  * The alternate stack and push vector remain empty.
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

/-- The charge, cursor, cleared push vector and empty alternate
stack are still live before the next opcode. -/
def LoopData (m : Memory) (flags : Word := 0) : Prop :=
  readLE m (child sp + 72) 8 = 2 ∧ readLE m (child sp + 208) 8 = 0x10000 + 2 ∧
  Eval.Dup.ReaderFields m (child sp) 0 ∧ readLE m (child sp + 336) 8 = 0 ∧
  readLE m (child sp + 344) 8 = 0 ∧ LockSlots m flags

/-- The first 352 bytes of the interpreter frame contain all
the references, counters, signature arguments and vectors for the next read. -/
theorem LoopData.after {heap : Memory} {flags : Word} (h : LoopData m flags)
    (same : ∀ i : Nat, i + 8 ≤ 352 →
      readLE heap (child sp + word i) 8 = readLE m (child sp + word i) 8) :
    LoopData heap flags := by
  obtain ⟨count, cursor, ⟨⟨a, b, c⟩, mask, depth, policy, empty⟩, alt, last, slots⟩ := h
  refine ⟨(same 72 (by decide)).trans count, (same 208 (by decide)).trans cursor,
    ⟨⟨(same 24 (by decide)).trans a, (same 32 (by decide)).trans b,
      (same 40 (by decide)).trans c⟩, (same 64 (by decide)).trans mask,
      (same 96 (by decide)).trans depth, (same 112 (by decide)).trans policy, ?_⟩,
    (same 336 (by decide)).trans alt, (same 344 (by decide)).trans last,
    slots.after ⟨same 48 (by decide), same 56 (by decide), same 80 (by decide),
      same 88 (by decide)⟩⟩
  apply empty.after
  intro i hi
  rw [BitVec.add_assoc]
  have offset : (312 : Word) + word i = word (312 + i) := by
    rw [word, word, BitVec.ofNat_add]
    rfl
  rw [offset]
  exact same _ (by omega)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The constructor preserves the control words and actual flag
argument of any locking call whose state satisfies the recorded entry condition. -/
theorem Writing.controlFrom {start : State → Prop} {flags : Word}
    (entry : Writing sig hash signature key ptr address array fresh x start)
    (initial : ∀ t, start t → LoopData t.mem flags) :
    LoopData x.mem flags := by
  obtain ⟨s, _, ret, _, _, _, _, before, init, _, mem, _⟩ := entry.prior
  obtain ⟨ready, enter, _⟩ := before
  obtain ⟨buffer, _, published, _⟩ := ready
  obtain ⟨prior, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, clear, _⟩ := buffer
  obtain ⟨_, _, _, _, _, built, _⟩ := published
  obtain ⟨_, _, _, _, _, _, _, _, _, writes, _⟩ := enter
  obtain ⟨_, _, _, _, _, _, effect, _⟩ := init
  apply (initial s prior).after
  intro i hi
  have callee : DisjointRead (child sp + -32) 32 (child sp) 352 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp) 352 := away (by decide)
  have localVec : DisjointRead (child sp + 816) 24 (child sp) 352 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp) 352 := away (by decide)
  rw [mem, effect, constructed_read _ (callee.field i 8 hi) (sha.field i 8 hi),
    writes _ _ (sha.field i 8 hi), built,
    Eval.Hash.outside ret.mem (localVec.field i 8 hi) (dst.field i 8 hi)]
  exact clear _ _ (localVec.field i 8 hi)

/-- The SHA constructor only needs the stack below the caller,
the destination and the receiver, leaving all control words intact. -/
theorem Writing.control (entry : Writing sig hash signature key ptr address array fresh x) :
    LoopData x.mem := by
  apply entry.controlFrom
  intro s prior
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cursor, count, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, frame, _, _, ⟨fields, _, slots⟩, _⟩ := prior
  exact ⟨count, cursor, fields, frame.alt, frame.last, slots⟩

/-- All four method responses and the second constructor preserve
the same controls as the first call, for an arbitrary flag argument. -/
theorem RipemdFinalizing.keepControl {start : State → Prop} {flags : Word}
    (run : RipemdFinalizing sig hash signature key ptr address array
      fresh one two three x z v w u t start) (fourth : Memory) (ctrl : LoopData x.mem flags) :
    LoopData (ripemdFinalized fourth t).mem flags := by
  apply ctrl.after
  intro i hi
  have low : DisjointRead 0x7000 scratchSize (child sp) 352 := away (by decide)
  have sha : DisjointRead receiver 104 (child sp) 352 := away (by decide)
  have temp : DisjointRead intermediate 32 (child sp) 352 := away (by decide)
  have ri : DisjointRead ripemdReceiver 96 (child sp) 352 := away (by decide)
  have dst : DisjointRead (reader 20) 20 (child sp) 352 := away (by decide)
  exact run.read fourth (low.field i 8 hi) (sha.field i 8 hi) (temp.field i 8 hi)
    (ri.field i 8 hi) (dst.field i 8 hi)

/-- Neither constructor nor any of the four independently
chosen method responses overwrites a live control word. -/
theorem RipemdFinalizing.control (run : RipemdFinalizing sig hash signature key ptr address array
    fresh one two three x z v w u t) (fourth : Memory) :
    LoopData (ripemdFinalized fourth t).mem :=
  run.keepControl fourth run.1.1.1.writing.control

omit supplied in
/-- The caller's live control words also survive the pop,
reallocation, memmove and release of the local vector. -/
theorem Stacked.control {flags : Word} (run : Stacked ptr address array fresh signature key out t)
    (ctrl : LoopData out.mem flags) : LoopData t.mem flags := by
  obtain ⟨u, copied, back⟩ := run.1
  apply ctrl.after
  intro i hi
  have upper : DisjointRead (sp + 64) 8 (child sp) 352 := away (by decide)
  have slot : DisjointRead (headers 4 + 48) 24 (child sp) 352 := away (by decide)
  have held : Span live (child sp) 352 := kept (by decide)
  exact copied.priorRead back (keepLow (held.field i 8 hi))
    (upper.field i 8 hi) (slot.field i 8 hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
