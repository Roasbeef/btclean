import BtcLean.Impl.ISA.RV64.EvalEqualArguments

/-!
  # RV64 Core tests the return value of memcmp

  RV64 uses a full-width zero test before releasing either operand.
  The library contract guarantees the extension of the returned C int.

  Checked claims:
  * The checked return block sets the bit exactly for zero.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Equal

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Dup (LoopRegs)

set_option maxRecDepth 65536

variable {p : Permissions} {base array a b : Word}
  {r regs : Nat → Word} {m : Memory} {s t : State}

/-- The linked return path sets the equality bit from the full
RV64 result and jumps to the first pop with the same bounds. -/
theorem equalityBit (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size) :
    CheckedArrives p ⟨base + 11180, r, m⟩ (fun t =>
      t.pc = base + 6194 ∧ t.regs 8 = (if r 10 = 0 then 1 else 0) ∧
      t.regs 25 = r 25 ∧ t.regs 26 = r 26 ∧ t.regs 20 = r 20 ∧
      LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  have zero : (r 10).toNat < (1 : Word).toNat ↔ r 10 = 0 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩
  · change (if (r 10).toNat < (1 : Word).toNat then 1 else 0) = _
    simp only [zero]
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.Eval.Equal
