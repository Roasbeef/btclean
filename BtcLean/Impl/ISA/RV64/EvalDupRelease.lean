import BtcLean.Impl.ISA.RV64.EvalDupGrowCall
import BtcLean.Impl.ISA.RV64.EvalPayloadRelease

/-!
  # Releasing the OP_DUP temporary on RV64

  The insertion helper gives the new stack item independent storage.
  EvalScript frees the temporary before checking the new depth.

  Checked claims:
  * The delete request names the temporary and its exact capacity.
  * The continuation rejoins the common depth check and preserves
    the caller's stack and loop registers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

/-- After insertion the handler reloads the temporary and requests
its release at the pinned sized delete entry. -/
theorem release (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (held : LoopRegs r regs) (head : Output.Header m (r 2 + 648) ptr (ptr + word n) (ptr + word n))
    (nonzero : ptr ≠ 0) :
    CheckedArrives p ⟨base + 4752, regs, m⟩ (fun t =>
      t.pc = base + 0x20e1ae ∧ t.regs 1 = base + 4782 ∧ t.regs 10 = ptr ∧
      t.regs 11 = word n ∧ LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [held 2 (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide), ?_⟩
  rw [head.1, ite_eq_left (by simpa using nonzero)]
  rv_window mapped ex
  have cap : readLE m (r 2 + 664) 8 = ptr + word n := by
    have eq := head.2.2
    rw [BitVec.add_assoc] at eq
    exact eq
  rw [held 2 (by decide), cap, BitVec.add_comm ptr, BitVec.add_sub_cancel,
    Guard.aligned_add ex.1 (by decide)]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    _, .refl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right]

/-- The linked return site jumps directly to the depth check
with the main stack and the interpreter registers intact. -/
theorem resume (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size) (held : LoopRegs r regs) :
    CheckedArrives p ⟨base + 4782, regs, m⟩ (fun t =>
      t.pc = base + 460 ∧ LoopRegs r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  refine ⟨_, .refl, rfl, ?_, rfl⟩
  intro j hj
  refine Eq.trans ?_ (held j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [put_apply, ite_eq_right, ite_true]

end BtcLean.Impl.ISA.RV64.Eval.Dup
