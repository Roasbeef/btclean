import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopSave

/-!
  # Select the allocation released by popstack

  The stack end determines the address of the last 24-byte slot.
  The nonnull case checks the saved guard before the tail call.

  Checked claims:
  * The helper decrements the actual end pointer and keeps the payload address.
  * The previously saved four words survive the decrement.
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

/-- The helper reads the last data pointer and moves the stack end
backward by one slot. A nonnull pointer takes the guard path. -/
theorem popNonzero {slot : Word}
    (mapped : Text.Mapped coreRV64PopStackBase coreRV64PopStack m)
    (ex : TextAccess permissions coreRV64PopStackBase coreRV64PopStack.size)
    (arg : r 10 = sp + 56) (last : r 14 = slot + 24)
    (read : DataAccess permissions.readable slot 8)
    (item : readLE m slot 8 = ptr) (nz : ptr ≠ 0) :
    CheckedArrives permissions ⟨coreRV64PopStackBase + 30, r, m⟩ (fun u =>
      u.pc = coreRV64PopStackBase + 44 ∧ u.regs 10 = ptr ∧
      (∀ j, j ∉ [10, 12, 15] → u.regs j = r j) ∧
      u.mem = store64 m (sp + 64) slot) := by
  rv_window mapped ex
  rw [last, BitVec.add_assoc, show (24 : Word) + -24 = 0#64 from rfl, BitVec.add_zero, item]
  refine ⟨read, ?_⟩
  rv_stores mapped ex as changed with [arg]
  rw [ite_eq_right (by simpa using nz)]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- The popstack frame and decremented caller end occupy different
regions, so all four saved words can be reloaded unchanged. -/
theorem popSaved (m : Memory) (r : Nat → Word) (slot : Word) :
    let after := store64 (popSave m r) (sp + 64) slot
    readLE after (popFrame + 8) 8 = 0xc0ffee ∧ readLE after (popFrame + 32) 8 = r 8 ∧
      readLE after (popFrame + 40) 8 = r 1 ∧ readLE after (popFrame + 24) 8 = r 9 := by
  simp (disch := apply away; decide) only [popSave, store64, Scan.read_eight,
    DisjointRead.read_store, true_and]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
