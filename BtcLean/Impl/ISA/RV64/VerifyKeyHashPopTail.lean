import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopRelease

/-!
  # The popstack tail call to sized delete

  The final nonnull branch reloads a capacity pointer from the last
  header and subtracts the allocation address. The tail call restores
  the link and stack before passing the byte count to sized delete.

  Checked claims:
  * An intact guard and the selected capacity determine the delete request.
  * The original stack pointer, link and active registers survive.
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

/-- With the guard and four saved fields intact, the nonempty
branch restores the interpreter and calls delete with the capacity
read from the last vector header. -/
theorem popTail {slot : Word} {n : Nat} {q : Nat → Word}
    (mapped : Text.Mapped coreRV64PopStackBase coreRV64PopStack m)
    (ex : TextAccess permissions coreRV64PopStackBase coreRV64PopStack.size)
    (top : r 2 = popFrame) (arg : r 10 = ptr) (cell : r 13 = 0x6028)
    (last : r 14 = slot + 24) (guard : readLE m 0x6028 8 = 0xc0ffee)
    (read : DataAccess permissions.readable (slot + 16) 8)
    (capacity : readLE m (slot + 16) 8 = ptr + word n)
    (held : readLE m (popFrame + 8) 8 = 0xc0ffee ∧ readLE m (popFrame + 32) 8 = q 8 ∧
      readLE m (popFrame + 40) 8 = q 1 ∧ readLE m (popFrame + 24) 8 = q 9)
    (original : q 2 = child sp)
    (prior : ∀ j, j ∉ [2, 10, 11, 12, 13, 14, 15] → r j = q j) :
    CheckedArrives permissions ⟨coreRV64PopStackBase + 44, r, m⟩ (fun u =>
      u.pc = coreRV64SizedDeleteBase ∧ u.regs 1 = q 1 ∧ u.regs 2 = child sp ∧
      u.regs 10 = ptr ∧ u.regs 11 = word n ∧ u.regs 8 = q 8 ∧
      DepthRegs q u.regs ∧ u.mem = m) := by
  rv_window mapped ex
  rw [top, cell, held.1, guard, ite_eq_right (by decide)]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rv_window mapped ex
  rw [top, last, BitVec.add_assoc, show (24 : Word) + -8 = 16 from rfl]
  refine ⟨read, access (by decide), access (by decide), access (by decide), ?_⟩
  rw [held.2.1, held.2.2.1, held.2.2.2, capacity, arg, BitVec.add_comm ptr, BitVec.add_sub_cancel]
  refine ⟨_, .refl, rfl, rfl, rfl, arg, rfl, rfl, ⟨?_, prior 20 (by decide)⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
    first | exact original.symm | rfl | exact prior _ (by decide)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
