import BtcLean.Impl.ISA.RV64.EvalHashRequest

/-!
  # The RV64 hash handler prepares the digest vector

  The first zero comes from a byte store. The linked caller sets
  the start and capacity fields and sends the tail to memset.

  Checked claims:
  * The caller reaches the PLT with a 19-byte request for the tail.
  * The top slot address and the loop registers survive.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Payload.Spare (writeWord)

set_option maxRecDepth 65536

variable {p : Permissions} {base ptr : Word} {r : Nat → Word} {m : Memory}

/-- Only the first byte and the first and third header fields
have been written when the caller reaches the PLT. -/
def prepare (m : Memory) (sp ptr : Word) : Memory :=
  store64 (store64 (storeLE 1 m ptr 0) (sp + 816#64) ptr) (sp + 832#64) (ptr + 20)

/-- The linked instructions write the first zero, set up the
header and call the stub with the 19 bytes starting at ptr + 1. -/
theorem tailCall (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (dest : r 10 = ptr) (size : r 8 = 20) (count : r 25 = 20)
    (space : Span p.writable ptr 20) :
    CheckedArrives p ⟨base + 1714, r, m⟩ (fun t =>
      t.pc = base + (-0x5e81b0) ∧ t.regs 1 = base + 1746 ∧ t.regs 10 = ptr + 1 ∧
      t.regs 11 = 0 ∧ t.regs 12 = 19 ∧ t.regs 8 = ptr + 20 ∧ t.regs 20 = r 20 ∧
      Dup.LoopRegs r t.regs ∧ t.mem = prepare m (r 2) ptr) := by
  rv_window mapped ex
  rw [dest]
  have first : Span p.writable ptr 1 := by simpa using space.field 0 1 (by decide)
  refine ⟨⟨Nat.mod_one _, first⟩, ?_⟩
  have head : Text.Mapped base coreRV64EvalScript (storeLE 1 m ptr 0) := by
    intro i hi
    exact (first.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (mapped i hi)
  rv_window head ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) head ?_
  intro start
  rv_window start ex
  refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) start ?_
  intro finish
  rv_window finish ex
  rw [Guard.aligned_add ex.1 (by decide), size, count, dest, BitVec.add_comm (20 : Word) ptr]
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.Eval.Hash
