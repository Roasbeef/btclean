import BtcLean.Impl.ISA.RV64.VerifyCopyAdvance
import BtcLean.Impl.ISA.RV64.StackCopyData

/-!
  # Copying a nonempty item into the RV64 backup stack

  The verifier reloads the source bounds after writing the new header.
  A one-byte item takes the inline branch. A longer item uses the
  memmove stub and returns two bytes before the common update.

  Checked claims:
  * Both branches preserve the caller, stack and witness registers.
  * The short branch copies the original source byte into the new allocation.
  * The bulk branch supplies the actual destination, source and size to the stub.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard buf : Word} {n : Nat}

/-- The linked verifier keeps the source range and the new slot live
through the dispatch, with the payload length in x25. -/
def CopyCursors (r regs out : Nat → Word) (sp guard : Word) (n : Nat) : Prop :=
  Live r sp guard out ∧ out 18 = regs 18 ∧ out 26 = regs 26 ∧ out 27 = regs 27 ∧
    out 21 = regs 21 ∧ out 22 = regs 22 ∧ out 25 = word n

/-- The one-byte path is ready to publish the copied byte. The longer
path reaches the memmove stub with its arguments and link in registers. -/
def CopyDispatch (r regs : Nat → Word) (base sp guard buf : Word) (n : Nat)
    (m : Memory) (t : State) : Prop :=
  CopyCursors r regs t.regs sp guard n ∧
    if n = 1 then
      t.pc = base + 820 ∧ t.regs 15 = regs 10 ∧
        Copy.Prefix (StackCopy.prepared m (regs 21) (regs 10) n) t.mem buf (regs 10) n n
    else
      t.pc = base + -6212034 ∧ t.regs 1 = base + 818 ∧ t.regs 10 = regs 10 ∧
        t.regs 11 = buf ∧ t.regs 12 = word n ∧
        t.mem = StackCopy.prepared m (regs 21) (regs 10) n

set_option maxHeartbeats 2200000 in
-- Both size branches decode after the three writes to the destination header.
/-- After the allocator returns, the verifier prepares the destination
header and dispatches on the reloaded length of the source item. -/
theorem dispatchCopy (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (input : Span p.readable buf n) (space : Span p.writable (regs 10) n)
    (apart : DisjointRead (regs 10) n buf n)
    (source : DisjointRead (regs 21) 24 (regs 22) 24)
    (live : Live r sp guard regs) (len : regs 25 = word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (first : readLE m (regs 22) 8 = buf)
    (last : readLE m (regs 22 + 8) 8 = buf + word n)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 772, regs, m⟩ (CopyDispatch r regs base sp guard buf n m) := by
  have fresh : Framed m m (regs 21) 24 := fun _ _ _ => rfl
  have a : DataAccess p.readable (regs 22) 8 :=
    ⟨src, by simpa using read.field 0 8 (by decide)⟩
  have b : DataAccess p.writable (regs 21) 8 :=
    ⟨aligned, by simpa using write.field 0 8 (by decide)⟩
  have stack := live.1
  rv_block mapped
  rw [len, BitVec.add_comm (word n)]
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
  have dist : buf + word n - buf = word n := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have tl : DisjointRead (regs 21) 24 (regs 22 + 8) 8 := source.field 8 8 (by decide)
  rw [frame _ _ hd, frame _ _ tl, first, last, dist]
  have small : ((word n).toInt ≤ (1 : Word).toInt) ↔ n ≤ 1 := by
    simp only [word, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, BitVec.reduceToNat]
    split_ifs <;> omega
  rw [← zero] at code ⊢
  by_cases one : n = 1
  · rw [ite_eq_left (by simpa only [decide_eq_true_eq, small] using one.le)]
    subst n
    rv_block code
    rv_block code
    refine ⟨⟨Nat.mod_one _, input⟩, ⟨Nat.mod_one _, space⟩, ?_⟩
    let init := StackCopy.prepared m (regs 21) (regs 10) 1
    have updated : Text.Mapped base verdictCode
        (storeLE 1 init (regs 10) (readLE init buf 1)) := by
      intro i hi
      exact (space.store_outside (p.protectedCode _ (ex.2.2 i hi)) _ _).trans (code i hi)
    rv_block updated
    refine ⟨_, .refl, ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
    · rw [ite_eq_left rfl]
      refine ⟨rfl, rfl, ?_⟩
      simpa only [word, BitVec.add_zero] using
        (Copy.start (m := init)).advance apart (by decide) (by decide)
  have large : ¬n ≤ 1 := by omega
  rw [ite_eq_right (by simpa only [decide_eq_true_eq, small] using large)]
  rv_block code
  rw [Guard.aligned_add ex.1 (by decide)]
  refine ⟨_, .refl, ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  · simpa (config := { decide := true }) only [Live, put_apply, ↓reduceIte] using live
  · rw [ite_eq_right one]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Verify
