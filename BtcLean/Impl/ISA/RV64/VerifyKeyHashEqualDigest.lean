import BtcLean.Impl.ISA.RV64.VerifyKeyHashEqualTop

/-!
  # RV64 Core releases the computed digest

  The reload after the first delete recovers the stack bounds
  from memory. The same end field is overwritten a second time.

  Checked claims:
  * The second delete requests the digest allocation at its exact size.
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

/-- Replacing the end pointer twice leaves only its last value. -/
theorem popped_threeItems :
    popped (threeItems m array) array = popped m array := by
  funext p
  simp only [popped, threeItems, store64, storeLE]
  split <;> rfl

/-- The second removal reloads the new end, drops the digest,
and reaches the linked sized delete with its 20-byte allocation.
The equality bit and the original two slots survive. -/
theorem popDigest
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (threeItems m array))
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (first : readLE m (sp + 56) 8 = array)
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array 96)
    (item : Core.Output.Holds m (array + 48) (payload 2) (payload 2 + 20)
      (Hash160.hash160 key)) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6228, r, threeItems m array⟩
      (fun call =>
        call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 6270 ∧
        call.regs 10 = payload 2 ∧ call.regs 11 = 20 ∧ call.regs 8 = r 8 ∧
        DepthRegs r call.regs ∧ call.mem = popped m array) := by
  have endAt : readLE (threeItems m array) (sp + 56 + 8) 8 = array + 72 :=
    readLE_store64 m (sp + 64) (array + 72)
  have bottom : readLE (threeItems m array) (sp + 56) 8 = array := by
    rw [threeItems, DisjointRead.read_field _ _ _ _ _ _ _ (by decide)]
    exact first
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [endAt, bottom, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, show (72 : Word) + -24 = 48 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  have ptr : readLE (threeItems m array) (array + 48) 8 = payload 2 :=
    ((gap.field 48 8 (by decide)).read_store _ _).trans item.1.1
  rw [ptr, ite_eq_right (by decide)]
  rv_window changed ex
  rw [show (72 : Word) + -8 = 64 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  have cap := item.1.2.2
  rw [BitVec.add_assoc, show (48 : Word) + 16 = 64 from rfl] at cap
  erw [(gap.field 64 8 (by decide)).read_store, threeItems,
    (gap.field 64 8 (by decide)).read_store, cap]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, popped_threeItems⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
