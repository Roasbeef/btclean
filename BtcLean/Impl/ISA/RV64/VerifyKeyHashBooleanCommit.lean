import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanFields

/-!
  # Publishing RV64 EQUALVERIFY results

  The vector end is relative to the allocated result. The array
  end is relative to the header storage. Core updates them in order.

  Checked claims:
  * Both result headers are published before the opcode branch.
  * The comparison bit, depth multiplier and loop registers remain live.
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

/-- Publishing one new item sets the vector end and advances
the stack end by exactly one header. -/
def commitBoolean (m : Memory) (bit : Bool) : Memory :=
  store64 (store64 m (headers 4 + 56) (booleanDestination bit + booleanLength bit))
    (sp + 64) (headers 4 + 72)

/-- Core publishes the result and recognizes EQUALVERIFY from
the opcode saved in the interpreter frame. -/
theorem commitResult {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56) (dst : r 15 = booleanDestination bit)
    (len : r 26 = booleanLength bit) (slot : r 25 = headers 4 + 48)
    (last : readLE m (sp + 64) 8 = headers 4 + 48)
    (code : readLE m (child sp + 204) 4 = 136) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6408, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 6430 ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = commitBoolean m bit) := by
  rv_window mapped ex
  rw [head, show sp + 56 + 8 = sp + 64 from rfl, last]
  refine ⟨access (by decide), ?_⟩
  rv_stores mapped ex as written with [slot, head, dst, len]
  rw [top]
  refine ⟨access (by decide), ?_⟩
  have first : DisjointRead (sp + 64) 8 (child sp + 204) 4 := away (by decide)
  have second : DisjointRead (headers 4 + 56) 8 (child sp + 204) 4 := away (by decide)
  erw [first.read_store, second.read_store, code, ite_eq_right (by decide)]
  refine ⟨_, .refl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
