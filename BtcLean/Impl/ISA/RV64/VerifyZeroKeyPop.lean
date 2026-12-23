import BtcLean.Impl.ISA.RV64.VerifyKeyHashClear

/-!
  # Removing the duplicated null vector after HASH160 on RV64

  Checked claims:
  * The checked null branch drops the third slot without a payload deletion.
  * The branch reaches the original spare-capacity test.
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

/-- A null top slot never reaches the sized-delete entry. Updating
the end field leaves two occupied slots and both spare slots. -/
theorem popNull
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56)
    (stack : Core.Output.Header m (sp + 56) array (array + 72) (array + 96))
    (slots : Span permissions.readable array 96) (align : array.toNat % 8 = 0)
    (item : readLE m (array + 48) 8 = 0) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 13070, r, m⟩ (fun t =>
      t.pc = coreRV64EvalScriptBase + 1852 ∧ t.regs 8 = array + 48 ∧
      LoopRegs r t.regs ∧ t.mem = popped m array) := by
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
  rw [item, ite_eq_left (by simp)]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

/-- The interpreter uses the spare header and the exact local
digest length to call operator new without growing the array. -/
theorem clearNullCall
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (top : r 2 = child sp)
    (endPtr : r 8 = array + 48)
    (cap : readLE m (sp + 72) 8 = array + 96)
    (slots : Span permissions.writable array 96) (align : array.toNat % 8 = 0)
    (beginPtr : readLE m (child sp + 816) 8 = reader 20)
    (finish : readLE m (child sp + 824) 8 = reader 20 + 20) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 1852, r, m⟩ (fun call =>
      call.pc = coreRV64OperatorNewBase ∧ call.regs 1 = coreRV64EvalScriptBase + 1912 ∧
      call.regs 10 = 20 ∧ LoopRegs r call.regs ∧ call.regs 8 = array + 48 ∧
      call.regs 20 = 20 ∧ call.mem = cleared m array) := by
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), ?_⟩
  erw [endPtr, cap, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [finish, beginPtr, endPtr, BitVec.add_assoc array, show (48 : Word) + 8 = 56 from rfl]
  refine resumeStore ex (Spend.rvSlot slots align (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  rw [endPtr]
  refine resumeStore ex (Spend.rvSlot slots align (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  rw [endPtr, BitVec.add_assoc array, show (48 : Word) + 16 = 64 from rfl]
  refine resumeStore ex (Spend.rvSlot slots align (by decide) (by decide) (by decide)) second ?_
  intro third
  rv_window third ex
  rv_window third ex
  rv_window third ex
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, endPtr, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
