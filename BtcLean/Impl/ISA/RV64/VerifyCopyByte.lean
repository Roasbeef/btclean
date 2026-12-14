import BtcLean.Impl.ISA.RV64.VerifyCopyPayload
import BtcLean.Impl.ISA.RV64.StackCopyData

/-!
  # Copying a single RV64 P2SH stack item

  Checked claims:
  * After the one-byte allocation the verifier copies the payload
    inline and advances the destination cursor to the end.
  * For a one-item source the next block installs the saved stack.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard buf : Word}

set_option maxHeartbeats 2000000 in
-- The size-one branch copies one byte without calling memmove.
/-- After the allocator returns, the linked verifier initializes
the new vector, copies one source byte and finishes the only element. -/
theorem copySingle (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (input : Span p.readable buf 1) (space : Span p.writable (regs 10) 1)
    (apart : DisjointRead (regs 10) 1 buf 1)
    (source : DisjointRead (regs 21) 24 (regs 22) 24)
    (target : DisjointRead (regs 10) 1 (regs 21) 24)
    (live : Live r sp guard regs) (len : regs 25 = 1) (stop : regs 27 = regs 22 + 24)
    (first : readLE m (regs 22) 8 = buf)
    (last : readLE m (regs 22 + 8) 8 = buf + 1)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 772, regs, m⟩ (fun t =>
      t.pc = base + 956 ∧ Live r sp guard t.regs ∧
      t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧
      Output.Filled (StackCopy.prepared m (regs 21) (regs 10) 1)
        t.mem (regs 21) (regs 10) (regs 10 + 1) buf 1) := by
  have fresh : Framed m m (regs 21) 24 := fun _ _ _ => rfl
  have a : DataAccess p.readable (regs 22) 8 :=
    ⟨src, by simpa using read.field 0 8 (by decide)⟩
  have b : DataAccess p.writable (regs 21) 8 :=
    ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  have stack := live.1
  rv_block mapped
  rw [len, BitVec.add_comm (1 : Word)]
  refine ⟨b, ?_⟩
  have zero : store64 m (regs 21) (regs 10) =
      storeLE 8 m (regs 21 + 0#64) (regs 10) := by rw [BitVec.add_zero]
  rw [zero]
  apply resumeSpill mapped safe
  · exact Framed.write (by decide) fresh
  intro current after
  rv_block current
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i code frame
  refine ⟨a, Spend.rvSlot read src (by decide) (by decide) (by decide), ?_⟩
  have hd : DisjointRead (regs 21) 24 (regs 22) 8 := by
    simpa using source.field 0 8 (by decide)
  have dist : buf + 1 - buf = (1 : Word) := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have tl : DisjointRead (regs 21) 24 (regs 22 + 8) 8 := source.field 8 8 (by decide)
  rw [frame _ _ hd, frame _ _ tl, first, last, dist,
    ite_eq_left (by decide)]
  rv_block code
  rv_block code
  refine ⟨⟨Nat.mod_one _, input⟩, ⟨Nat.mod_one _, space⟩, ?_⟩
  rw [← zero] at code ⊢
  let init := StackCopy.prepared m (regs 21) (regs 10) 1
  have updated : Text.Mapped base verdictCode
      (storeLE 1 init (regs 10) (readLE init buf 1)) := by
    intro i hi
    exact (space.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (code i hi)
  rv_block updated
  rv_block updated
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have done : Output.Filled init
      (store64 (storeLE 1 init (regs 10) (readLE init buf 1)) (regs 21 + 8) (regs 10 + 1))
      (regs 21) (regs 10) (regs 10 + 1) buf 1 := by
    apply (StackCopy.prepared_header m (regs 21) (regs 10) 1).filled target
    simpa only [word, BitVec.add_zero] using
      (Copy.start (m := init)).advance apart (by decide) (by decide)
  have finalCode : Text.Mapped base verdictCode
      (store64 (storeLE 1 init (regs 10) (readLE init buf 1)) (regs 21 + 8) (regs 10 + 1)) := by
    apply Scan.Framed.mapped _ safe updated
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  rv_block finalCode
  rw [stop, ite_eq_left (by simp)]
  refine ⟨_, .refl, rfl, ?_, rfl, rfl, done⟩
  simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live

end BtcLean.Impl.ISA.RV64.Verify
