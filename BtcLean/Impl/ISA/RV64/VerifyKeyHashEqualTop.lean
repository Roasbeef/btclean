import BtcLean.Impl.ISA.RV64.VerifyKeyHashCompared
import BtcLean.Impl.ISA.RV64.VerifyKeyHashDepthRegs

/-!
  # RV64 Core releases the commitment after comparison

  EQUALVERIFY removes both operands on either decision. The upper
  vector is the commitment, backed by the fourth allocation.

  Checked claims:
  * The first delete receives the exact pointer and capacity.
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

/-- The first release shortens the active array by one header. -/
def threeItems (m : Memory) (array : Word) : Memory :=
  store64 m (sp + 64) (array + 72)

/-- Core loads the top pointer before publishing the shorter
stack. It passes the original capacity of the locking commitment
to sized delete and keeps the comparison bit. -/
theorem popCommitment
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (start : r 25 = array) (stop : r 26 = array + 96)
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array 96)
    (item : Core.Output.Holds m (array + 72) (payload 3) (payload 3 + 20) hash) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6194, r, m⟩ (fun call =>
      call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 6228 ∧
      call.regs 10 = payload 3 ∧ call.regs 11 = 20 ∧ call.regs 8 = r 8 ∧
      DepthRegs r call.regs ∧ call.mem = threeItems m array) := by
  rv_window mapped ex
  rw [start, stop, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [stop, head, BitVec.add_assoc array, show (96 : Word) + -24 = 72 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  rw [item.1.1, ite_eq_right (by decide)]
  rv_window changed ex
  rw [stop, BitVec.add_assoc array, show (96 : Word) + -8 = 88 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  have cap := item.1.2.2
  rw [BitVec.add_assoc, show (72 : Word) + 16 = 88 from rfl] at cap
  erw [(gap.field 88 8 (by decide)).read_store, cap]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
