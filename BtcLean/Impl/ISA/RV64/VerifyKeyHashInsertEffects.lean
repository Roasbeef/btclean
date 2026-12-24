import BtcLean.Impl.ISA.RV64.VerifyKeyHashInserted

/-!
  # The net effect of a one-byte RV64 insertion

  The script builder needs its saved frame and the exact byte sequence
  for both the marker and the following PUSHDATA1 length.

  Checked claims:
  * The size increases by one and the byte equals the original argument.
  * A second insertion preserves the first byte.
  * Every read outside the two modified regions is unchanged.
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

/-- The original object and the insert frame delimit all memory changes. -/
theorem Inserted.same (h : Inserted k z y) {a : Word} {n : Nat}
    (below : DisjointRead insertFrame 64 a n) (above : DisjointRead pushObject 32 a n) :
    readLE y.mem a n = readLE z.mem a n := by
  rw [h.mem]
  exact (insertWrite_frame _ _ h.small a n above).trans (insertSave_frame _ _ a n below)

/-- The final byte really is the original byte addressed by the caller.
Neither allocating the frame nor writing the size can change its value. -/
theorem Inserted.byte (h : Inserted k z y) :
    y.mem (pushObject + k) = z.mem (z.regs 12) := by
  have before := insertSave_frame z.mem z.regs _ _ h.source.2.1
  rw [h.mem, insertWrite, before, readByte]
  simp [storeLE, BitVec.truncate, BitVec.zeroExtend]

/-- Reading the four-byte prevector length field recovers exactly the
unsigned low 32 bits of the size register. -/
theorem readStoredSize (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = (v.truncate 32).zeroExtend 64 := by
  have off (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, off, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp

/-- The new size is exactly one greater than the old end offset. -/
theorem Inserted.count (h : Inserted k z y) :
    readLE y.mem (pushObject + 28) 4 = k + 1 := by
  have small := h.small
  rw [h.mem, insertWrite]
  have gap : DisjointRead (pushObject + k) 1 (pushObject + 28) 4 := by
    rcases small with rfl | rfl <;> exact away (by decide)
  rw [gap.read_store, readStoredSize]
  rcases small with rfl | rfl <;> rfl

/-- A second header insertion leaves the first byte unchanged. -/
theorem Inserted.first (h : Inserted 1 z y) : y.mem pushObject = z.mem pushObject := by
  have same := insertSave_frame z.mem z.regs
  have guard : DisjointRead insertFrame 64 pushObject 1 := away (by decide)
  have val := same.byte guard (i := 0) (by decide)
  rw [h.mem, insertWrite]
  simp (config := { decide := true }) only [storeLE, ↓reduceIte]
  simpa [word] using val

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The zero-count reply and the checked insertion preserve the linked image. -/
theorem Inserted.image (h : Inserted k z y) (image : ScriptImage script z.mem) :
    ScriptImage script y.mem := by
  obtain ⟨back, via, pre, out, run, _, last, rfl⟩ := h.path
  exact (via.image image).trace (run.tail last)

omit supplied in
/-- The actual incoming link and all nonvolatile builder registers survive. -/
theorem Inserted.live (h : Inserted k z y) (regs : BuildLive r array z.regs) :
    BuildLive r array y.regs := by
  obtain ⟨_, top, gp, tp, s0, _, s2, _, _, s5, _, _, s8, s9, s10, s11⟩ := h.back.2
  refine ⟨top.trans regs.1, s0.trans regs.2.1, s2.trans regs.2.2.1, s5.trans regs.2.2.2.1, ?_⟩
  intro j hj
  refine Eq.trans ?_ (regs.2.2.2.2 j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

omit supplied in
/-- The earlier builder save area remains intact across the nested call. -/
theorem Inserted.saved (h : Inserted k z y) (slots : BuilderSaved r z.mem) :
    BuilderSaved r y.mem := by
  have kept (a : Word) (n : Nat) (lo : DisjointRead insertFrame 64 a n)
      (hi : DisjointRead pushObject 32 a n) := h.same lo hi
  simpa (disch := exact away (by decide)) only [BuilderSaved, kept] using slots

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
