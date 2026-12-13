import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # Core's RV64 memmove import

  The executable contains a PLT entry. The dynamic loader resolves the
  corresponding jump slot. On an already resolved call the stub reads
  that slot and transfers control to the library address.

  Checked claims:
  * The stack helper calls this stub at the same relocation bias.
  * The linked instructions read the slot named by the ELF relocation.
  * The jump preserves the original link, stack and arguments. Only
    the two scratch registers used by the stub can change.
-/

namespace BtcLean.Impl.ISA.RV64.Memmove

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages

variable {base bias fn : Word} {p : Permissions} {r : Nat → Word} {m : Memory}

/-- The stack copy call lands on the memmove stub at the same bias. -/
theorem copy_address (bias : Word) :
    bias + coreRV64StackCopyBase + -5882670 = bias + coreRV64MemmovePLTBase := by
  rw [BitVec.add_assoc]
  rfl

/-- Both the code and jump slot addresses are relocated by the same bias. -/
theorem slot_address (bias : Word) :
    bias + coreRV64MemmovePLTBase + 0xca2b38#64 = bias + coreRV64MemmoveSlot := by
  rw [BitVec.add_assoc]
  rfl

private theorem throughStub
    (mapped : Text.Mapped base coreRV64MemmovePLT m)
    (slot : DataAccess p.readable (base + 0xca2b38#64) 8)
    (resolved : readLE m (base + 0xca2b38#64) 8 = fn)
    (even : fn &&& ~~~1 = fn)
    (ex : TextAccess p base coreRV64MemmovePLT.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = fn ∧ t.regs 6 = base + 12 ∧ t.regs 28 = fn ∧ t.mem = m ∧
      ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j) := by
  rw [← BitVec.add_zero base]
  rv_block mapped
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rw [resolved, even]
  refine ⟨slot, _, .refl, rfl, rfl, rfl, rfl, ?_⟩
  intro j a b
  simp [put_apply, a, b]

/-- On a resolved jump slot, the PLT code reaches the library entry
with the caller's arguments and return address intact. -/
theorem arrives
    (mapped : Text.Mapped (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT m)
    (slot : DataAccess p.readable (bias + coreRV64MemmoveSlot) 8)
    (resolved : readLE m (bias + coreRV64MemmoveSlot) 8 = fn)
    (even : fn &&& ~~~1 = fn)
    (ex : TextAccess p (bias + coreRV64MemmovePLTBase) coreRV64MemmovePLT.size) :
    CheckedArrives p ⟨bias + coreRV64MemmovePLTBase, r, m⟩ (fun t =>
      t.pc = fn ∧ t.regs 6 = bias + coreRV64MemmovePLTBase + 12 ∧ t.regs 28 = fn ∧
      t.mem = m ∧ ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j) := by
  rw [← slot_address] at slot resolved
  exact throughStub mapped slot resolved even ex

end BtcLean.Impl.ISA.RV64.Memmove
