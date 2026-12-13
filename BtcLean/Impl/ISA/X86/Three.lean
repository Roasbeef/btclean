import BtcLean.Impl.ISA.X86.OneByte
import BtcLean.Impl.ISA.X86.BarrierResult

/-!
  # Three pointer writes in the x86-64 tokenizer

  Checked claims:
  * The call reaches the linked three-word stub with the return
    address of the first store and all three pointer values.
  * The caller fills the reserved space with the new opcode,
    the old opcode and the old data pointer in that order.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The linked call saves the address of the first buffer store
and passes the new record and both overwritten pointers. -/
theorem callThree (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m) :
    Arrives ⟨btcdAMD64NextBase + 120, r, f, m, fs⟩ (fun t =>
      t.pc = Barrier.entry true ∧
      t.mem = store64 m (r 4 - 8) (btcdAMD64NextBase + 133) ∧ t.fsBase = fs ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 14 = r 14 ∧ t.regs 0 = r 0 ∧ t.regs 7 = r 7 ∧
      t.regs 1 = readLE m (r 0 + 40) 8 ∧ t.regs 2 = readLE m (r 0 + 48) 8 ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47) := by
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After the three-word reservation the caller writes the new opcode
and the two overwritten pointers before it changes the receiver. -/
theorem fillThree (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (safe : DisjointRead (r 11) 24 btcdAMD64NextBase btcdAMD64Next.size) :
    let out := Spill.save (r 11) 0 m [r 7, r 1, r 2]
    Reaches ⟨btcdAMD64NextBase + 133, r, f, m, fs⟩ ⟨btcdAMD64NextBase + 144, r, f, out, fs⟩ := by
  have first : DisjointRead (r 11) 8 btcdAMD64NextBase btcdAMD64Next.size := fun i hi =>
    le_trans (by decide : 8 ≤ 24) (safe i hi)
  have one := mapped.afterStore 8 (r 7) first
  have two := mapped_store (off := 8) (n := 8) (v := r 1) safe (by decide) one
  apply show ∀ {s t : State}, Arrives s (· = t) → Reaches s t from by
    rintro s t ⟨_, path, rfl⟩
    exact path
  x86_block mapped
  simp only [zeroAdd, show r 11 + 0 = r 11 from BitVec.add_zero _]
  x86_block one
  simp only [zeroAdd]
  x86_block two
  simp only [zeroAdd]
  simp only [Spill.save, show r 11 + word 0 = r 11 from BitVec.add_zero _]
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.Next
