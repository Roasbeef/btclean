import BtcLean.Impl.ISA.RV64.OneByte
import BtcLean.Impl.ISA.RV64.BarrierResult
import BtcLean.Impl.ISA.RV64.Trampoline

/-!
  # Three pointer writes in the RV64 tokenizer

  Checked claims:
  * The call reaches the linked three-word stub with the return
    address of the first store and all three pointer values.
  * The caller fills the reserved space with the new opcode,
    the old opcode and the old data pointer in that order.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 8192

/-- The call goes through the linked trampoline with the original
receiver, record and overwritten pointers. The link points to the
first buffer store. -/
theorem callThree (r : Nat → Word) (m : Memory)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (tramp : Mapped btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline m) :
    Arrives ⟨btcdRV64NextBase + 146, r, m⟩ (fun t =>
      t.pc = Barrier.entry true ∧ t.mem = m ∧ t.regs 1 = btcdRV64NextBase + 158 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.regs 5 = r 5 ∧
      t.regs 6 = readLE m (r 10 + 40) 8 ∧ t.regs 7 = readLE m (r 10 + 48) 8) := by
  rv_block mapped
  have jump := Trampoline.gcWriteBarrier3 tramp
  apply show ∀ regs, Arrives ⟨btcdRV64GCWriteBarrier3TrampolineBase, regs, m⟩
      (fun t => t.pc = Barrier.entry true ∧ t.mem = m ∧ t.regs 1 = regs 1 ∧
        t.regs 2 = regs 2 ∧ t.regs 27 = regs 27 ∧ t.regs 10 = regs 10 ∧ t.regs 5 = regs 5 ∧
        t.regs 6 = regs 6 ∧ t.regs 7 = regs 7) from by
    intro regs
    obtain ⟨t, path, pc, mem, keep⟩ := jump regs
    exact ⟨t, path, pc, mem, keep 1 (by decide), keep 2 (by decide), keep 27 (by decide),
      keep 10 (by decide), keep 5 (by decide), keep 6 (by decide), keep 7 (by decide)⟩

/-- After the three-word reservation the caller writes the new opcode
and the two overwritten pointers before it changes the receiver. -/
theorem fillThree (r : Nat → Word) (m : Memory)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (safe : DisjointRead (r 24) 24 btcdRV64NextBase btcdRV64Next.size) :
    let out := Spill.save (r 24) 0 m [r 5, r 6, r 7]
    Reaches ⟨btcdRV64NextBase + 158, r, m⟩ ⟨btcdRV64NextBase + 170, r, out⟩ := by
  have first : DisjointRead (r 24) 8 btcdRV64NextBase btcdRV64Next.size := fun i hi =>
    le_trans (by decide : 8 ≤ 24) (safe i hi)
  have one := mapped.afterStore 8 (r 5) first
  have two := mapped_store (off := 8) (n := 8) (v := r 6) safe (by decide) one
  apply show ∀ {s t : State}, Arrives s (· = t) → Reaches s t from by
    rintro s t ⟨_, path, rfl⟩
    exact path
  rv_block mapped
  rv_block one
  rv_block two
  simp only [Spill.save, show r 24 + word 0 = r 24 from BitVec.add_zero _]
  exact ⟨_, .refl, rfl⟩

end BtcLean.Impl.ISA.RV64.Next
