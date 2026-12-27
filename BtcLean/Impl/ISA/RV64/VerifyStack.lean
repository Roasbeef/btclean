import BtcLean.Impl.ISA.LoopVerify
import BtcLean.Impl.ISA.RV64.VerifyLoop

/-!
  # abstractVerify on RV64 as a function on the main stack

  OP_EQUALVERIFY and OP_NUMEQUALVERIFY end with a call of abstractVerify. They
  have their own opcode record and their own error code.

  Checked claims:
  * With any opcode record and any error code, the call removes a true item and
    fails for a false item or an empty stack.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Handler
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Script (castToBool)

variable {j : Job} {lib : Library}

/-- abstractVerify removes a true item, for every opcode record and every error
code. -/
theorem verify_stack {op : UInt8} {code : Word}
    (link : ∀ v m, j.extra v.I m → VerifyBoolCode (ground j v m) lib) (deep : 232 ≤ j.need)
    (price : ∀ n ≤ 29, j.H.charge 24 + j.H.charge n + j.H.charge 24 ≤ j.fee) :
    StackRuns j lib btcdRV64AbstractVerifyBase (verifyArgs code) op verifyRule := by
  rintro v s rfl ⟨pc, even, stack, thread, ⟨rec, vm, -⟩, given⟩
  obtain ⟨items, eq, st, few⟩ := given.items
  replace few := Nat.le_of_add_right_le few
  have area := given.area
  have place : (⟨s.regs 2, v.a.depth, 48⟩ : StackArea) = v.a := by rw [stack, ← area.2]
  refine verifyBool (op := v.op) (cost := j.fee) (d := v.a.depth) (link v _ given.extra)
    ⟨pc, even, thread, place ▸ given.stage⟩ (deep.trans area.1) st few rec vm price given.enough
    fun t back spent value => .done ⟨back, ?_⟩
  rw [stack] at spent
  refine ⟨spent.wider (fun r mem => ?_) le_rfl, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [stackCells, slots, ground]
  rw [eq]
  cases items with
  | nil => exact value
  | cons x rest =>
    unfold Verified at value
    by_cases yes : castToBool x.bytes
    · simp only [yes, ↓reduceIte] at value
      simp only [verifyRule, List.map_cons, yes, ↓reduceIte]
      refine ⟨value.1, fun _ => False, rest, fun _ none => none.elim, rfl, ?_⟩
      have left : Stacked j.p v.I t.mem (j.pl.vm + 296) j.pl.main j.pl.rows rest := value.2
      simpa only [or_false] using left
    · simp only [yes, Bool.false_eq_true, ↓reduceIte] at value
      simp only [verifyRule, List.map_cons, yes, Bool.false_eq_true, ↓reduceIte]
      exact value

end BtcLean.Impl.ISA.RV64.Loop
