import BtcLean.Impl.ISA.RV64.VerifyKeyHashDrop

/-!
  # The RV64 stack slot for the computed digest

  Core reads the vector length from the local object. The
  stack has room for a third vector after the duplicate is
  released, so the caller can initialize it in place.

  Checked claims:
  * The cleared slot is the third header in the existing array.
  * The allocation request is for exactly twenty bytes.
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

/-- The end, begin and capacity stores clear the vacant header. -/
def cleared (m : Memory) (array : Word) : Memory :=
  store64 (store64 (store64 m (array + 56) 0) (array + 48) 0) (array + 64) 0

/-- The interpreter uses the spare header and the exact local
digest length to call operator new without growing the array. -/
theorem clearCall
    (mapped : Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript m)
    (ex : TextAccess permissions coreRV64EvalScriptBase coreRV64EvalScript.size)
    (head : r 9 = sp + 56) (top : r 2 = child sp)
    (endPtr : readLE m (sp + 64) 8 = array + 48)
    (cap : readLE m (sp + 72) 8 = array + 96)
    (slots : Span permissions.writable array 96) (align : array.toNat % 8 = 0)
    (beginPtr : readLE m (child sp + 816) 8 = reader 20)
    (finish : readLE m (child sp + 824) 8 = reader 20 + 20) :
    CheckedArrives permissions ⟨coreRV64EvalScriptBase + 1850, r, m⟩ (fun call =>
      call.pc = coreRV64OperatorNewBase ∧ call.regs 1 = coreRV64EvalScriptBase + 1912 ∧
      call.regs 10 = 20 ∧ LoopRegs r call.regs ∧ call.regs 8 = array + 48 ∧
      call.regs 20 = 20 ∧ call.mem = cleared m array) := by
  rv_window mapped ex
  rw [head]
  refine ⟨access (by decide), access (by decide), ?_⟩
  erw [endPtr, cap, ite_eq_left (by simp)]
  rv_window mapped ex
  rw [top]
  refine ⟨access (by decide), access (by decide), ?_⟩
  rw [finish, beginPtr]
  refine resumeStore ex (Spend.rvSlot slots align (by decide) (by decide) (by decide)) mapped ?_
  intro first
  rv_window first ex
  refine resumeStore ex (Spend.rvSlot slots align (by decide) (by decide) (by decide)) first ?_
  intro second
  rv_window second ex
  refine resumeStore ex (Spend.rvSlot slots align (by decide) (by decide) (by decide)) second ?_
  intro third
  rv_window third ex
  rv_window third ex
  rv_window third ex
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
