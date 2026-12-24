import BtcLean.Impl.ISA.RV64.VerifyKeyHashMarkerReach

/-!
  # The RV64 PUSHDATA1 length argument

  The one-byte length immediately follows the marker. The call rereads
  the original signature from the same two live vector slots.

  Checked claims:
  * The vector bound supplies both machine reads.
  * The builder passes its low length byte by reference at the end iterator.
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

variable {n : Nat} {q : Nat → Word}

section AnyRoom

variable [room : StackRoom]

/-- The original signature header carries its end pointer and the two
naturally aligned reads that the builder repeats after insertion. -/
def SignatureHeader (m : Memory) (array ptr : Word) (n : Nat) : Prop :=
  readLE m array 8 = ptr ∧ readLE m (array + 8) 8 = ptr + word n ∧
  DataAccess permissions.readable array 8 ∧ DataAccess permissions.readable (array + 8) 8

/-- Ownership of the two interpreter entries supplies the two pointer
loads from the first entry. -/
theorem signatureHeader (store : SignatureStore m signature key ptr address array) :
    SignatureHeader m array ptr signature.length := by
  obtain ⟨contents, _, slots⟩ := store.contents
  have align : array.toNat % 8 = 0 := by have := slots.2.2.1; omega
  have read := slots.1.2.1
  have two := room.two
  exact ⟨contents.head.1.1, contents.head.1.2.1,
    ⟨align, by simpa using read.field 0 8 (by omega)⟩,
    Spend.rvSlot read align (by change 8 + 8 ≤ _; omega) (by decide) (by decide)⟩

end AnyRoom

omit room in
/-- The PUSHDATA1 branch loads the original vector again and supplies its
length by reference as the second byte immediately after the first. -/
theorem lengthInsert
    (mapped : Text.Mapped coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript m)
    (ex : TextAccess permissions coreRV64BuildSignatureScriptBase coreRV64BuildSignatureScript.size)
    (held : BuildLive r array q) (one : readLE m (pushObject + 28) 4 = 1)
    (vector : SignatureHeader m array ptr n) :
    CheckedArrives permissions ⟨coreRV64BuildSignatureScriptBase + 250, q, m⟩ (fun t =>
      t.pc = coreRV64PrevectorInsertBase ∧ t.regs 1 = coreRV64BuildSignatureScriptBase + 288 ∧
      BuildLive r array t.regs ∧ t.regs 10 = pushObject ∧ t.regs 11 = pushObject + 1 ∧
      t.regs 12 = builderFrame + 29 ∧ t.mem = storeLE 1 m (builderFrame + 29) (word n)) := by
  obtain ⟨top, src, dst, guard, high⟩ := held
  obtain ⟨first, last, start, stop⟩ := vector
  change q 18 = pushObject at dst
  rv_window mapped ex
  rw [dst, one]
  refine ⟨access (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [src, first]
  erw [last]
  refine ⟨start, stop, ?_⟩
  rw [BitVec.add_comm ptr, BitVec.add_sub_cancel]
  rv_stores mapped ex as saved with [top]
  rw [dst]
  refine ⟨_, .refl, rfl, rfl, ⟨top, src, dst, guard, ?_⟩, rfl, rfl, rfl, rfl⟩
  intro j hj
  have same := high j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact same

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
