import BtcLean.Impl.ISA.RV64.VerifyKeyHashDecisionStack

/-!
  # Check the linked popstack prologue

  The same helper can drop a true EQUALVERIFY result and later remove
  either CHECKSIG argument. Its short stack frame lies below the active
  interpreter and stores both saved registers, the link and the guard.

  Checked claims:
  * A nonempty vector takes the pop branch with its original end pointer.
  * Only the new 48-byte frame changes.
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

/-- The linked helper reserves 48 bytes below the interpreter frame. -/
def popFrame : Word := child sp + -48

/-- The helper saves the caller link, two callee registers and the canary. -/
def popSave (m : Memory) (r : Nat → Word) : Memory :=
  store64 (store64 (store64 (store64 m (popFrame + 40) (r 1))
    (popFrame + 32) (r 8)) (popFrame + 24) (r 9)) (popFrame + 8) 0xc0ffee

/-- All reads disjoint from the helper frame survive its prologue. -/
theorem popSave_frame (m : Memory) (r : Nat → Word) :
    Framed m (popSave m r) popFrame 48 := by
  intro a n gap
  unfold popSave
  erw [(gap.storeField 8 8 (by decide)).read_store, (gap.storeField 24 8 (by decide)).read_store,
    (gap.storeField 32 8 (by decide)).read_store, (gap.storeField 40 8 (by decide)).read_store]

/-- The loaded popstack saves its frame, checks that the vector
is nonempty and keeps the actual end pointer in a4. -/
theorem savePop {first last : Word}
    (mapped : Text.Mapped coreRV64PopStackBase coreRV64PopStack m)
    (ex : TextAccess permissions coreRV64PopStackBase coreRV64PopStack.size)
    (top : r 2 = child sp) (arg : r 10 = sp + 56)
    (cell : readLE m 0xd04a98 8 = 0x6028) (guard : readLE m 0x6028 8 = 0xc0ffee)
    (start : readLE m (sp + 56) 8 = first) (finish : readLE m (sp + 64) 8 = last)
    (hasItem : first ≠ last) :
    CheckedArrives permissions ⟨coreRV64PopStackBase, r, m⟩ (fun u =>
      u.pc = coreRV64PopStackBase + 30 ∧ u.regs 2 = popFrame ∧ u.regs 10 = sp + 56 ∧
      u.regs 13 = 0x6028 ∧ u.regs 14 = last ∧
      (∀ j, j ∉ [2, 11, 12, 13, 14] → u.regs j = r j) ∧ u.mem = popSave m r) := by
  rv_window mapped ex
  simp only [BitVec.reduceNeg, BitVec.reduceAdd, arg, top]
  change readLE m (coreRV64PopStackBase + 0x6bcdd8#64) 8 = 0x6028 at cell
  rw [cell, start]
  refine ⟨access (by decide), access (by decide), access (by decide), ?_⟩
  rv_stores mapped ex as written with [top]
  change readLE m (sp + 64#64) 8 = last at finish
  simp (disch := exact away (by decide)) only [DisjointRead.read_store, guard, finish]
  refine ⟨access (by decide), ?_⟩
  rv_stores written ex as guarded with []
  rw [ite_eq_right (by simpa using hasItem)]
  refine ⟨_, .refl, rfl, rfl, arg, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
