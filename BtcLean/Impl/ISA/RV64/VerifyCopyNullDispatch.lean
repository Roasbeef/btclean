import BtcLean.Impl.ISA.RV64.VerifyCopyAdvance

/-!
  # The RV64 empty-vector dispatch

  Checked claims:
  * A null source produces a null copied vector without a bulk transfer.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory} {base sp guard : Word}

/-- The null-vector path reaches the common end store with all three
destination pointers cleared and no payload transfer. -/
theorem dispatchNull
    (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (live : Live r sp guard regs)
    (source : DisjointRead (regs 21) 24 (regs 22) 24)
    (nilPtr : regs 15 = 0) (len : regs 25 = 0)
    (first : readLE m (regs 22) 8 = 0)
    (last : readLE m (regs 22 + 8) 8 = 0)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 774, regs, m⟩ (fun t =>
      t.pc = base + 820 ∧ Live r sp guard t.regs ∧ t.regs 15 = 0 ∧ t.regs 25 = 0 ∧
      (∀ j, j ∈ [18, 21, 22, 26, 27] → t.regs j = regs j) ∧
      Output.Header t.mem (regs 21) 0 0 0 ∧ Framed m t.mem (regs 21) 24) := by
  have fresh : Framed m m (regs 21) 24 := fun _ _ _ => rfl
  have input : DataAccess p.readable (regs 22) 8 :=
    ⟨src, by simpa using read.field 0 8 (by decide)⟩
  have output : DataAccess p.writable (regs 21) 8 :=
    ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  rv_block mapped
  refine ⟨output, ?_⟩
  rw [nilPtr]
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
  refine ⟨input, Spend.rvSlot read src (by decide) (by decide) (by decide), ?_⟩
  have hd : DisjointRead (regs 21) 24 (regs 22) 8 := by
    simpa using source.field 0 8 (by decide)
  have tl : DisjointRead (regs 21) 24 (regs 22 + 8) 8 := source.field 8 8 (by decide)
  rw [frame _ _ hd, frame _ _ tl, first, last, BitVec.sub_self, ite_eq_left (by decide)]
  rv_block code
  refine ⟨_, .refl, rfl, ?_, nilPtr, rfl, ?_, ?_, frame⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  · dsimp only
    rw [nilPtr, len]
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => arg 2; rw [← BitVec.add_zero (regs 21)]
      rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
        DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]
    · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]
    · rw [Scan.read_eight]

end BtcLean.Impl.ISA.RV64.Verify
