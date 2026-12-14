import BtcLean.Impl.ISA.RV64.EvalHashFill

/-!
  # RV64 hash selection after the digest allocation

  The saved opcode survives both the allocator and the call to
  memset. The interpreter reloads it and publishes the end pointer
  before deciding which hash implementation to invoke.

  Checked claims:
  * The saved OP_HASH160 selects the SHA-256 context setup.
  * The only store writes the vector's end pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base : Word} {r : Nat → Word} {m : Memory}

/-- The linked branch chain reloads opcode 169, sets the vector's
end pointer and reaches the hash context with the top slot intact. -/
theorem publish (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (read : Span p.readable (r 2) 1744) (write : Span p.writable (r 2) 1744)
    (aligned : (r 2).toNat % 8 = 0) (opcode : readLE m (r 2 + 204) 4 = 169) :
    CheckedArrives p ⟨base + 1746, r, m⟩ (fun t =>
      t.pc = base + 12938 ∧ t.regs 20 = r 20 ∧ Dup.LoopRegs r t.regs ∧
      t.mem = store64 m (r 2 + 824) (r 8)) := by
  rv_window mapped ex
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
  intro done
  rv_window done ex
  rw [opcode, ite_eq_left (by decide)]
  rv_window done ex
  rv_window done ex
  rv_window done ex
  rv_window done ex
  refine ⟨_, .refl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.Eval.Hash
