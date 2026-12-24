import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigSetup

/-!
  # Enter the pinned RV64 EvalChecksig helper

  The helper has eight register arguments and two more words at the
  top of the interpreter stack. The last byte store initializes its
  Boolean output. The four spill values are still observations here.

  Checked claims:
  * The inverse of three used for stack depth survives this step.
  * The JAL reaches the pinned helper and records EvalScript+7352 as its return link.
  * The error and Boolean pointers occupy the outgoing stack slots.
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

/-- The Boolean byte starts at one in the outgoing call memory. -/
def sigMemory (m : Memory) : Memory :=
  storeLE 1 (sigStack m) (child sp + 202) 1

/-- The outgoing stack words and result byte can all be read back. -/
theorem sigMemory_slots (m : Memory) :
    readLE (sigMemory m) (child sp) 8 = 0x4000 ∧
    readLE (sigMemory m) (child sp + 8) 8 = child sp + 202 ∧
    readLE (sigMemory m) (child sp + 202) 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigMemory, DisjointRead.read_store (away (by decide)), sigStack, readLE_store64]
  · rw [sigMemory, DisjointRead.read_store (away (by decide)), sigStack,
      DisjointRead.read_store (away (by decide)), sigPointer, readLE_store64]
  simp [sigMemory, readLE, storeLE]

/-- The registers and stacked arguments at the helper entry, for a script
that ends at `stop`. -/
def SigArgsAt (stop : Word) (m : Memory) (array version : Word) (t : State) : Prop :=
  t.pc = coreRV64EvalCheckSigBase ∧ t.regs 1 = coreRV64EvalScriptBase + 7352 ∧
  t.regs 2 = child sp ∧ (child sp).toNat % 16 = 0 ∧
  SigWords m array t.regs ∧ t.regs 13 = stop ∧ t.regs 17 = version ∧
  readLE t.mem (t.regs 2) 8 = 0x4000 ∧
  readLE t.mem (t.regs 2 + 8) 8 = child sp + 202 ∧
  readLE t.mem (child sp + 202) 1 = 1

/-- The helper receives eight register arguments and the two
outgoing pointers. The version and four spill words refer to the
original reached state, before any outgoing stores. -/
abbrev SigArgs (m : Memory) (array version : Word) (t : State) : Prop :=
  SigArgsAt (0x10000 + 25) m array version t

/-- The last byte store, two moves and the linked jump establish
all ten arguments and the return link at the helper entry. -/
theorem sigJump {before : Memory} {stop : Word}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript (sigStack before))
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (endAt : r 27 = stop)
    (inputs : SigWords before array r) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 7338, r, sigStack before⟩ (fun t =>
      SigArgsAt stop before array (r 21) t ∧ DepthRegs r t.regs ∧ t.mem = sigMemory before) := by
  rv_window mapped ex
  rv_stores mapped ex as ready with [top]
  obtain ⟨a, b, c, d, e, f⟩ := inputs
  obtain ⟨err, ptr, value⟩ := sigMemory_slots before
  refine ⟨_, .refl, ⟨rfl, rfl, top, by decide, ⟨a, b, c, d, e, f⟩,
    endAt, rfl, ?_, ?_, value⟩, ⟨?_, rfl⟩, rfl⟩
  · change readLE (sigMemory before) (r 2) 8 = 0x4000
    rw [top, err]
  · change readLE (sigMemory before) (r 2 + 8) 8 = child sp + 202
    rw [top, ptr]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
