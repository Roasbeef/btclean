import BtcLean.Impl.ISA.MemmoveImage
import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.X86.Tactic

/-!
  # Core's x86-64 memmove import

  The executable supplies an indirect jump through a dynamic slot.
  The loader must already have resolved that slot. We stop at the
  library entry, where the copy contract starts.

  Checked claims:
  * The helper calls the linked stub at the same load bias.
  * The checked jump reads the slot named by the ELF relocation.
  * Only the instruction pointer changes.
-/

namespace BtcLean.Impl.ISA.X86.Memmove

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {base bias fn fs : Word} {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}

/-- The stack helper's relative call reaches the memmove stub. -/
theorem copy_address (bias : Word) :
    bias + coreAMD64StackCopyBase + -7766048 = bias + coreAMD64MemmovePLTBase := by
  rw [BitVec.add_assoc]
  rfl

/-- The effective address uses the end of the six-byte instruction. -/
theorem slot_address (bias : Word) :
    bias + coreAMD64MemmovePLTBase + 0xf64da8#64 = bias + coreAMD64MemmoveSlot := by
  rw [BitVec.add_assoc]
  rfl

private theorem throughStub
    (mapped : Mapped base coreAMD64MemmovePLT m)
    (slot : UserSpan p.readable (base + 0xf64da8#64) 8)
    (value : readLE m (base + 0xf64da8#64) 8 = fn)
    (valid : fn.toNat < 2 ^ 47)
    (ex : UserSpan p.executable base coreAMD64MemmovePLT.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t => t = ⟨fn, r, f, m, fs⟩) := by
  rw [← BitVec.add_zero base]
  x86_block mapped
  simp only [BitVec.reduceAdd, value]
  exact ⟨slot, valid, _, .refl, rfl⟩

/-- The linked import reads the relocated slot and jumps to its
resolved address with the same registers, flags and memory. -/
theorem arrives
    (mapped : Mapped (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT m)
    (ex : UserSpan p.executable (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size)
    (slot : UserSpan p.readable (bias + coreAMD64MemmoveSlot) 8)
    (value : readLE m (bias + coreAMD64MemmoveSlot) 8 = fn)
    (valid : fn.toNat < 2 ^ 47) :
    CheckedTrace p ⟨bias + coreAMD64MemmovePLTBase, r, f, m, fs⟩ ⟨fn, r, f, m, fs⟩ := by
  rw [← slot_address] at slot value
  obtain ⟨_, _, path, rfl⟩ := throughStub (r := r) (f := f) (fs := fs) mapped slot value valid ex
  exact path

end BtcLean.Impl.ISA.X86.Memmove
