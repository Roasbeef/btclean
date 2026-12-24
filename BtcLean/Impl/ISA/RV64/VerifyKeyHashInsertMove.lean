import BtcLean.Impl.ISA.RV64.VerifyKeyHashInsertSave

/-!
  # The empty suffix in RV64 prevector insertion

  The supplied iterator is the end of an empty or one-byte inline
  script. The compiler still calls memmove to shift the suffix.

  Checked claims:
  * The checked call passes the end and its successor with byte count zero.
  * The resolved service returns at the actual link with the insertion cursor intact.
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

variable {k : Word} {q : Nat → Word}

/-- The inline insert computes the requested end offset, advances
the destination by one and passes count zero to the linked copy stub. -/
theorem insertMove (mapped : Text.Mapped coreRV64PrevectorInsertBase coreRV64PrevectorInsert m)
    (ex : TextAccess permissions coreRV64PrevectorInsertBase coreRV64PrevectorInsert.size)
    (kept : InsertLive r q) (dst : q 10 = pushObject) (pos : q 11 = pushObject + k)
    (cap : q 14 = 28) (count : q 15 = k) (small : k = 0 ∨ k = 1) :
    CheckedArrives permissions ⟨coreRV64PrevectorInsertBase + 42, q, m⟩ (fun t =>
      t.pc = coreRV64MemmovePLTBase ∧ t.regs 1 = coreRV64PrevectorInsertBase + 76 ∧
      InsertLive r t.regs ∧ t.regs 18 = pushObject + k ∧ t.regs 10 = pushObject + k + 1 ∧
      t.regs 11 = pushObject + k ∧ t.regs 12 = 0 ∧ t.mem = m) := by
  rv_window mapped ex
  rw [count, cap, ite_eq_right (by rcases small with rfl | rfl <;> decide)]
  rv_window mapped ex
  have delta : ((q 11 - q 10).truncate 32).signExtend 64 = k := by
    rw [pos, dst, BitVec.add_comm pushObject, BitVec.add_sub_cancel]
    rcases small with rfl | rfl <;> rfl
  rw [delta, count, kept.2.1, BitVec.sub_self]
  refine ⟨_, .refl, rfl, rfl, ⟨kept.1, kept.2.1, kept.2.2.1, kept.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  · intro j hj
    have same := kept.2.2.2.2 j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual trailing iterator makes the shift a zero-count move.
The library resumes with the seven saved words and the cursor for the
inserted byte still in place. -/
theorem shiftInline (image : ScriptImage script s.mem) (size : script.length ≤ 10000)
    (entry : s.pc = coreRV64PrevectorInsertBase)
    (top : s.regs 2 = builderFrame) (dst : s.regs 10 = pushObject)
    (endAt : s.regs 11 = pushObject + k) (small : k = 0 ∨ k = 1)
    (count : readLE s.mem (pushObject + 28) 4 = k)
    (cell : readLE s.mem 0xd04a98 8 = 0x6028) (guard : readLE s.mem 0x6028 8 = 0xc0ffee) :
    ∃ back, ZeroMove (coreRV64PrevectorInsertBase + 76) insertFrame
      (pushObject + k) (pushObject + k + 1) s back ∧
      back.pc = coreRV64PrevectorInsertBase + 76 ∧ InsertLive s.regs back.regs ∧
      back.regs 18 = pushObject + k ∧ back.mem = insertSave s.mem s.regs := by
  have loaded := image.mapped size (imageIndex coreRV64PrevectorInsertBase) rfl (by decide +kernel)
  have ex := executable .prevectorInsert (by decide +kernel)
  obtain ⟨a, first, pc, liveAt, obj, pos, cap, len, saved⟩ :=
    saveInsert loaded ex top dst endAt small count cell guard
  rw [← entry] at first
  obtain ⟨b, next, jump, link, held, cursor, toAddr, fromAddr, zero, mem⟩ :=
    insertMove (first.mapped loaded ex.2) ex liveAt obj pos cap len small
  rw [← pc] at next
  have trace := first.trans next
  obtain ⟨back, move, ra, same, keep⟩ :=
    zeroMove ((image.trace trace).move size) jump link (by decide) held.1 (by decide)
      fromAddr toAddr zero (access (by rcases small with rfl | rfl <;> decide))
      (by rcases small with rfl | rfl <;> exact ⟨by decide, writable (by decide) (by decide)⟩)
  refine ⟨back, move.prepend trace, ra, ⟨(keep 2 (by decide)).trans held.1,
    (keep 8 (by decide)).trans held.2.1, (keep 19 (by decide)).trans held.2.2.1,
    (keep 20 (by decide)).trans held.2.2.2.1, ?_⟩, (keep 18 (by decide)).trans cursor,
    same.trans (mem.trans saved)⟩
  intro j hj
  refine (keep j ?_).trans (held.2.2.2.2 j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
