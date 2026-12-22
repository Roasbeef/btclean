import BtcLean.Impl.ISA.RV64.VerifyCopyAdvance

/-!
  # The null vector branch of the RV64 P2SH copy loop

  Checked claims:
  * A null source clears the header and bypasses the allocator.
  * No payload allocation, transfer or release occurs in this iteration.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard : Word}

/-- Clearing the destination for a null source reaches the common
vector initialization code without calling the allocator. -/
theorem copyNullPayload
    (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (live : Live r sp guard regs)
    (first : readLE m (regs 22) 8 = 0)
    (last : readLE m (regs 22 + 8) 8 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 834, regs, m⟩ (fun t =>
      t.pc = base + 774 ∧ Live r sp guard t.regs ∧ t.regs 15 = 0 ∧ t.regs 25 = 0 ∧
      (∀ j, j ∈ [18, 21, 22, 26, 27] → t.regs j = regs j) ∧
      Framed m t.mem (regs 21) 24) := by
  have fresh : Framed m m (regs 21) 24 := fun _ _ _ => rfl
  have input : DataAccess p.readable (regs 22) 8 :=
    ⟨src, by simpa using read.field 0 8 (by decide)⟩
  have output : DataAccess p.writable (regs 21) 8 :=
    ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  rv_block mapped
  refine ⟨Spend.rvSlot read src (by decide) (by decide) (by decide), input, output, ?_⟩
  rw [first, last]
  have zero : store64 m (regs 21) 0 = storeLE 8 m (regs 21 + 0#64) 0 := by
    rw [BitVec.add_zero]
  rw [zero]
  apply resumeSpill mapped safe
  · exact Framed.write (by decide) fresh
  intro current after
  have stack := live.1
  rv_block current
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i code frame
  rw [BitVec.sub_self]
  rv_block code
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, ?_, frame⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl

end BtcLean.Impl.ISA.RV64.Verify
