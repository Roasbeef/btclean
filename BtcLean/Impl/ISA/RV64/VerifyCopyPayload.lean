import BtcLean.Impl.ISA.RV64.VerifyCopyRequest

/-!
  # Saving the new RV64 P2SH vector and starting its first element

  Checked claims:
  * A nonempty payload of 1 to 520 bytes reaches operator new with
    its exact length and the cleared destination header.
  * The returned allocation pointer is saved at offset 16.
  * The verifier starts the first copy with the original bounds
    and no other writes to the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard : Word}

/-- At a nonempty stack copy the verifier saves the returned vector
pointer and reaches the first element with the source cursors intact. -/
theorem saveCopyVector (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 24 base verdictCode.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (more : regs 27 ≠ regs 22)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 748, regs, m⟩ (fun t =>
      t.pc = base + 834 ∧ t.mem = store64 m (sp + 16) (regs 10) ∧
      Live r sp guard t.regs ∧ t.regs 21 = regs 10 ∧
      ∀ j, j ≠ 21 → t.regs j = regs j) := by
  have stack := live.1
  have fresh : Framed m m sp 24 := fun _ _ _ => rfl
  rv_block mapped
  rv_spill mapped safe stack write aligned
  rw [ite_eq_left (bne_iff_ne.mpr more)]
  refine ⟨_, .refl, rfl, rfl, ?_, rfl, ?_⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · intro j ne
    simp [put_apply, ne]

/-- One nonempty source vector requests exactly its payload size
after clearing all three pointers in the destination header. -/
theorem requestCopyPayload {buf : Word} {n : Nat}
    (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (live : Live r sp guard regs) (pos : 0 < n) (limit : n ≤ 520)
    (first : readLE m (regs 22) 8 = buf)
    (last : readLE m (regs 22 + 8) 8 = buf + word n)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 834, regs, m⟩ (fun t =>
      t.pc = base + 0x20a77c ∧ t.regs 1 = base + 772 ∧ t.regs 10 = word n ∧
      Live r sp guard t.regs ∧ t.regs 25 = word n ∧
      (∀ j, j ∈ [18, 21, 22, 26, 27] → t.regs j = regs j) ∧
      Output.Header t.mem (regs 21) 0 0 0 ∧ Framed m t.mem (regs 21) 24) := by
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
  have distance : buf + word n - buf = word n := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have size : (word n).toNat = n := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ne : buf + word n ≠ buf := by
    intro eq
    rw [eq, BitVec.sub_self] at distance
    rw [← distance, BitVec.toNat_zero] at size
    omega
  rw [distance, ite_eq_left (bne_iff_ne.mpr ne)]
  rv_block code
  have nonneg : ¬ (word n).toInt < BitVec.toInt (0 : Word) := by
    simp only [BitVec.toInt_eq_toNat_cond, size, BitVec.reduceToNat]
    omega
  rw [ite_eq_right (by simpa using nonneg)]
  rv_block code
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, frame⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · conv_lhs => arg 2; rw [← BitVec.add_zero (regs 21)]
      rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide),
        DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]
    · rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), Scan.read_eight]
    · rw [Scan.read_eight]

end BtcLean.Impl.ISA.RV64.Verify
