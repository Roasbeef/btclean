import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanCommit

/-!
  # Both RV64 EQUALVERIFY branches

  A mismatch jumps to the error path with the false object still
  on the stack. A match calls popstack before the next opcode.

  Checked claims:
  * The live comparison bit selects the error block or the linked popstack call.
  * Both branches preserve memory and the interpreter registers.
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

/-- The first destination after testing the computed Boolean. -/
def decisionTarget (bit : Bool) : Word :=
  if bit then coreRV64PopStackBase else coreRV64EvalScriptBase + 15818

/-- A match calls popstack on the caller's real stack and sets
its return link. A mismatch jumps directly to the error handler. -/
theorem branchResult {bit : Bool}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (check : r 8 = booleanLength bit) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6430, r, m⟩ (fun t =>
      t.pc = decisionTarget bit ∧
      (bit = true → t.regs 1 = coreRV64EvalScriptBase + 6442 ∧ t.regs 10 = sp + 56) ∧
      t.regs 8 = r 8 ∧ DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [check]
  cases bit
  · rw [ite_eq_right (by decide)]
    rv_window mapped ex
    exact ⟨_, .refl, rfl, by simp, check, ⟨fun _ _ => rfl, rfl⟩, rfl⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  refine ⟨_, .refl, rfl, fun _ => ⟨rfl, head⟩, check, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
