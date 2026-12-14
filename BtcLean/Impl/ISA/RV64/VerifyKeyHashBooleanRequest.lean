import BtcLean.Impl.ISA.RV64.VerifyKeyHashBooleanClear

/-!
  # RV64 Core allocates only for the true Boolean

  The empty object needs no allocation. The nonempty one has a
  saved length of one, and the digest allocation is no longer live.

  Checked claims:
  * A mismatch skips allocation. A match requests one byte at the actual link.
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

/-- The mismatch path skips operator new, sets the destination
pointer to zero and rejoins the header stores. -/
theorem emptyBoolean
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6332, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 6356 ∧ t.regs 15 = 0 ∧
      t.regs 25 = r 25 ∧ t.regs 26 = r 26 ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- A nonempty true vector passes the signed length check and
requests exactly its saved one-byte length at the linked entry. -/
theorem trueBoolean
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (positive : r 13 = 1)
    (saved : readLE m (child sp + 120) 8 = 1) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6336, r, m⟩ (fun t =>
      t.pc = coreRV64OperatorNewBase ∧ t.regs 1 = coreRV64EvalScriptBase + 6354 ∧
      t.regs 10 = 1 ∧ t.regs 25 = r 25 ∧ t.regs 26 = r 26 ∧ t.regs 8 = r 8 ∧
      DepthRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [positive, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [top, saved]
  refine ⟨access (by decide), _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, rfl⟩, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- At this one-byte allocation site the pool reuses the address
previously occupied by the now released digest. -/
theorem booleanReply (pc : s.pc = coreRV64OperatorNewBase)
    (link : s.regs 1 = coreRV64EvalScriptBase + 6354) (length : s.regs 10 = 1) :
    respond s = some (VerifyWitness.allocate s (payload 2)) := by
  rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link, length]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
