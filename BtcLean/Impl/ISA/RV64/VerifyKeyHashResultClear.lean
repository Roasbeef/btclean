import BtcLean.Impl.ISA.RV64.VerifyKeyHashFalseSelected
import BtcLean.Impl.ISA.RV64.VerifyStackSlot

/-!
  # Initializing the CHECKSIG result slot

  Unlike the earlier comparison, CHECKSIG consumes the last two items.
  The first slot is free and the selected vector has zero or one byte.

  Checked claims:
  * The linked constructor obtains its length from the selected static header.
  * An empty result skips allocation and supplies a null data pointer.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open VerifyWitness (sp)
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
open Eval.Payload.Sequence (Store)
open BtcLean.Script (findAndDelete payToPubKeyHashScript pushEncoding)
open Verify (child)

open Core.SequencePool (headers payload)
open TokenizerImages (coreRV64OperatorNewBase)
open VerifySequencePool (respond)
open Eval.Dup (LoopRegs)

variable {bit : Bool}

variable [room : StackRoom (BitVec 64)]

/-- The constructor clears the first available slot and records
the byte count of the selected Boolean in a temporary word. -/
def clearResultSlot (m : Memory) (bit : Bool) : Memory :=
  store64 (store64 (store64 (store64 m (headers room.slots) 0) (headers room.slots + 8) 0)
    (headers room.slots + 16) 0) (child sp + 120) (booleanLength bit)

/-- The interpreter obtains the actual length from the static vector.
It skips the allocation branch precisely for the empty result. -/
theorem clearResult
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (slot : r 25 = headers room.slots) (source : r 26 = booleanVector bit)
    (header : Core.Output.Header m (booleanVector bit) (booleanStart bit)
      (booleanStart bit + booleanLength bit) (booleanStart bit + booleanLength bit)) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7474, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + (if bit then 7508 else 7504) ∧
      t.regs 13 = booleanLength bit ∧ t.regs 25 = headers room.slots ∧
      t.regs 26 = booleanVector bit ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = clearResultSlot m bit) := by
  rv_window mapped ex
  rw [source]
  have beginOk : DataAccess permissions.readable (booleanVector bit) 8 := by
    cases bit <;> exact access (by decide)
  have endOk : DataAccess permissions.readable (booleanVector bit + 8) 8 := by
    cases bit <;> exact access (by decide)
  refine ⟨endOk, beginOk, ?_⟩
  rw [header.1, header.2.1]
  rv_slots mapped ex as stored with [slot, top]
  rw [BitVec.add_comm (booleanStart bit), BitVec.add_sub_cancel]
  refine ⟨_, .refl, ?_, rfl, slot, source, rfl, ⟨?_, rfl⟩, rfl⟩
  · cases bit <;> rfl
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

omit room in
/-- The empty result uses a null pointer and never calls the allocator. -/
theorem emptyResult
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7504, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 7528 ∧ t.regs 15 = 0 ∧
      t.regs 25 = r 25 ∧ t.regs 26 = r 26 ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
