import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # Core's RV64 memset import

  The executable contains a PLT entry. The dynamic loader resolves the
  corresponding jump slot. On an already resolved call the stub reads
  that slot and transfers control to the library address.

  Checked claims:
  * The linked instructions read the slot named by the ELF relocation.
  * The jump preserves the original link, stack and arguments. Only
    the two scratch registers used by the stub can change.
-/

namespace BtcLean.Impl.ISA.RV64.Memset

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages

variable {base bias fn : Word} {p : Permissions} {r : Nat → Word} {m : Memory}

/-- Both the code and jump slot addresses are relocated by the same bias. -/
theorem slot_address (bias : Word) :
    bias + coreRV64MemsetPLTBase + 0xca2ed0#64 = bias + coreRV64MemsetSlot := by
  rw [BitVec.add_assoc]
  rfl

private theorem throughStub
    (mapped : Text.Mapped base coreRV64MemsetPLT m)
    (slot : DataAccess p.readable (base + 0xca2ed0#64) 8)
    (resolved : readLE m (base + 0xca2ed0#64) 8 = fn)
    (even : fn &&& ~~~1 = fn)
    (ex : TextAccess p base coreRV64MemsetPLT.size) :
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
    (mapped : Text.Mapped (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT m)
    (slot : DataAccess p.readable (bias + coreRV64MemsetSlot) 8)
    (resolved : readLE m (bias + coreRV64MemsetSlot) 8 = fn)
    (even : fn &&& ~~~1 = fn)
    (ex : TextAccess p (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size) :
    CheckedArrives p ⟨bias + coreRV64MemsetPLTBase, r, m⟩ (fun t =>
      t.pc = fn ∧ t.regs 6 = bias + coreRV64MemsetPLTBase + 12 ∧ t.regs 28 = fn ∧
      t.mem = m ∧ ∀ j, j ≠ 6 → j ≠ 28 → t.regs j = r j) := by
  rw [← slot_address] at slot resolved
  exact throughStub mapped slot resolved even ex

end BtcLean.Impl.ISA.RV64.Memset
