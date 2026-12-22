import BtcLean.Impl.ISA.RV64.VerifyKeyHashPopActive

/-!
  # Return from popstack to the two-item limit test

  The linked continuation uses the saved modular inverse rather than
  loading it again. Both alternate-stack cursors are still zero.

  Checked claims:
  * The exact limit check reaches the instruction that advances the opcode position.
  * The interpreter retains both unlocking items at this point.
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

/-- After popstack, two main-stack items and no alternate items
pass the limit check with the original loop registers and memory. -/
theorem checkPair {last : Word}
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (top : r 2 = child sp) (head : r 9 = sp + 56) (inv : r 20 = 0xaaaaaaaaaaaaaaab)
    (stack : Core.Output.Header m (sp + 56) array (array + 48) last)
    (first : readLE m (child sp + 336) 8 = 0) (stop : readLE m (child sp + 344) 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 6442, r, m⟩ (fun v =>
      v.pc = coreRV64EvalScriptBase + 508 ∧ LoopRegs r v.regs ∧ v.mem = m) := by
  rv_window mapped ex
  rv_window mapped ex
  rw [top, head, inv]
  iterate 4 refine ⟨access (by decide), ?_⟩
  erw [stack.1, stack.2.1, first, stop]
  rv_window mapped ex
  rw [inv, BitVec.add_comm array, BitVec.add_sub_cancel, ite_eq_left (by decide)]
  refine ⟨_, .refl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The successful comparison resumes the loop at the next-position
test with the selected input's two unlocking items. -/
theorem Active.afterPop {ctx : LoopFrame}
    (state : Active hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) u ctx)
    (pc : u.pc = coreRV64EvalScriptBase + 6442) (size : hash.length = 20)
    (inv : u.regs 20 = 0xaaaaaaaaaaaaaaab) :
    CheckedArrives permissions u (fun v =>
      v.pc = coreRV64EvalScriptBase + 508 ∧
      Active hash [(ptr, signature), (address, key)] array 3 3 (0x10000 + 24) v ctx) := by
  obtain ⟨_, dst, _, regs⟩ := state.regs
  obtain ⟨_, _, _, _, _, first, last, _⟩ := state.control
  obtain ⟨mapped, ex⟩ := state.image.interpreter size
  obtain ⟨v, steps, loc, keep, mem⟩ :=
    checkPair mapped ex regs.1.1 (regs.1.2.2.2.1.trans dst) inv state.store.header first last
  rw [← pc] at steps
  exact ⟨v, steps, loc, state.preserved mem keep⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
