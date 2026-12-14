import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanSelect
import BtcLean.Impl.ISA.RV64.VerifyKeyHashStores

/-!
  # The RV64 Boolean copy chooses its allocation path

  Core initializes the spare header one word at a time and keeps
  the byte length in its own frame across operator new.

  Checked claims:
  * Only the nonempty Boolean vector takes the allocation branch.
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

/-- The spare vector is cleared before the selected length is
saved at offset 120 in the active interpreter frame. -/
def clearedBoolean (m : Memory) (bit : Bool) : Memory :=
  store64 (store64 (store64 (store64 m (headers 4 + 48) 0) (headers 4 + 56) 0)
    (headers 4 + 64) 0) (child sp + 120) (booleanLength bit)

/-- The length stored in the frame is the difference between
the loaded endpoints. A nonempty object takes the allocation
branch and an empty object takes the null-pointer branch. -/
theorem clearBoolean {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (slot : r 25 = headers 4 + 48) (source : r 26 = booleanVector bit)
    (header : Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit)) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6302, r, m⟩ (fun t =>
      t.pc = (if bit then coreRV64EvalScriptBase + 6336 else coreRV64EvalScriptBase + 6332) ∧
      t.regs 13 = booleanLength bit ∧ t.regs 25 = headers 4 + 48 ∧
      t.regs 26 = booleanVector bit ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = clearedBoolean m bit) := by
  rv_window mapped ex
  rw [source]
  have beginOk : DataAccess permissions.readable (booleanVector bit) 8 := by
    cases bit <;> exact access (by decide)
  have endOk : DataAccess permissions.readable (booleanVector bit + 8) 8 := by
    cases bit <;> exact access (by decide)
  refine ⟨endOk, beginOk, ?_⟩
  rw [header.1, header.2.1]
  rv_stores mapped ex as stored with [slot, top]
  have minus : booleanStart bit + booleanLength bit - booleanStart bit = booleanLength bit := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [minus]
  refine ⟨_, .refl, ?_, rfl, slot, source, rfl, ⟨?_, rfl⟩, rfl⟩
  · cases bit <;> rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
