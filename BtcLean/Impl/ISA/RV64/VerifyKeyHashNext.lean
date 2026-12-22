import BtcLean.Impl.ISA.RV64.VerifyKeyHashActive

/-!
  # The next RV64 Core opcode position

  The linked increment counts opcodes while the cursor counts
  bytes and the stack tracks occupied slots. None are interchangeable.

  Checked claims:
  * A nonempty suffix returns to the reader with the next opcode position.
  * The commitment push reaches the fourth opcode with two charges.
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

open Core.StackItems (Items)
variable {items : Items} {position count : Nat} {cursor : Word}
  {op : UInt8} {tail : List UInt8}

variable {ctx : LoopFrame}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Passing the size check and reaching a nonempty suffix advances
the opcode position by one without touching the byte cursor,
stack, reader or operation count. -/
theorem Active.advance (state : Active hash items array position count cursor s ctx)
    (pc : s.pc = coreRV64EvalScriptBase + 508) (size : hash.length = 20)
    (small : position < 10000)
    (view : Core.ScriptRange s.mem cursor (0x10000 + 25) (op :: tail)) :
    ∃ t, CheckedTrace permissions s t ∧ t.pc = coreRV64EvalScriptBase + 372 ∧
      t.mem = s.mem ∧ Active hash items array (position + 1) count cursor t ctx := by
  obtain ⟨r, dst, obj, caller, ⟨top, gp, tp, stk, script, err⟩, ver, idx, active, last⟩ :=
    state.caller
  obtain ⟨mapped, ex⟩ := state.image.interpreter size
  obtain ⟨regs, path, pos, flag, keep⟩ :=
    Eval.Payload.advancePush (r := s.regs) (regs := s.regs) (suffix := op :: tail)
      mapped ex (by rw [top]; exact readable (by decide)) (by rw [top]; decide)
      (fun _ _ => rfl) active idx small
      (by rw [top]; exact state.control.2.2.2.1)
      (by rw [top, state.current, last]; exact view)
  rw [← pc] at path
  refine ⟨⟨coreRV64EvalScriptBase + 372, regs, s.mem⟩, path, rfl, rfl, state.image,
    state.control, (keep 21 (by decide)).trans state.baseVersion, ⟨r, dst, obj, caller,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, pos, flag, ?_⟩,
    state.current, state.vector, state.store⟩
  all_goals
    simp (disch := decide) only [keep, top, gp, tp, stk, script, err, ver, last]

/-- The original locking program reaches the reader at its fourth
opcode after the successful in-place insertion. -/
theorem PushedCommitment.next
    (run : PushedCommitment hash signature key ptr address array fresh out z)
    (origin : FromHandler sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    ∃ t, CheckedTrace permissions z t ∧ t.pc = coreRV64EvalScriptBase + 372 ∧
      t.mem = z.mem ∧ Active hash (hashItems ptr address signature key hash)
        array 3 2 (0x10000 + 23) t := by
  obtain ⟨_, _, placed⟩ := run.1
  have state := run.active origin
  exact state.advance placed.2.1 size (by decide) (state.image.suffix size)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
