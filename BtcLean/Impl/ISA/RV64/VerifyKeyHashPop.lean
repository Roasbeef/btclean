import BtcLean.Impl.ISA.RV64.VerifyKeyHashRest

/-!
  # RV64 Core pops the duplicated key

  The hash temporary is ready. The caller shortens the
  main stack by one header and releases the allocation
  owned by that last header.

  Checked claims:
  * The linked call passes the copied key and its original length.
  * The caller updates only the main stack end pointer.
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

/-- Removing the third vector changes only the stack's end word. -/
def popped (m : Memory) (array : Word) : Memory :=
  store64 m (sp + 64) (array + 48)

/-- The checked pop reads a real three-element stack, subtracts
one vector header, and calls sized delete on the nonempty copy. -/
theorem popCall
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56)
    (stack : Core.Output.Header m (sp + 56) array (array + 72) (array + 96))
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (gap : DisjointRead (sp + 64) 8 array 96)
    (item : Core.Output.Holds m (array + 48) fresh (fresh + word key.length) key)
    (nz : fresh ≠ 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13070, r, m⟩ (fun call =>
      call.pc = coreRV64SizedDeleteBase ∧ call.regs 1 = coreRV64EvalScriptBase + 1850 ∧
      call.regs 10 = fresh ∧ call.regs 11 = word key.length ∧
      LoopRegs r call.regs ∧ call.mem = popped m array) := by
  rv_window mapped ex
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [stack.1, stack.2.1, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [head, BitVec.add_assoc, show (72 : Word) + -24 = 48 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  refine resumeStore ex ⟨by decide, writable (by decide) (by decide)⟩ mapped ?_
  intro changed
  rv_window changed ex
  rw [item.1.1, ite_eq_right (by simpa using nz)]
  rv_window changed ex
  rw [show (72 : Word) + -8 = 64 from rfl]
  refine ⟨Spend.rvSlot slots align (by decide) (by decide) (by decide), ?_⟩
  have cap := item.1.2.2
  rw [BitVec.add_assoc, show (48 : Word) + 16 = 64 from rfl] at cap
  erw [(gap.field 64 8 (by decide)).read_store, cap,
    BitVec.add_comm fresh, BitVec.add_sub_cancel]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
