import BtcLean.Impl.ISA.RV64.Next
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Checked access on entry to the fork RV64 tokenizer

  A stopped tokenizer reads its error and may read the signed cursor
  and length. Only the live branch may update the ordinal. A stopped
  receiver therefore needs no write permission.

  Checked claims:
  * The entry reaches the stopped epilogue or the live lookup.
  * Exhaustion or a previous error gives a checked zero return.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (Stopped signed32)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 16384

variable {p : Permissions}

/-- The guard and receiver are readable, the spill is readable and
writable, and the mapped code is executable. -/
structure EntryAccess (p : Permissions) (r : Nat → Word) : Prop where
  /-- The tokenizer starts on a valid instruction boundary. -/
  text : TextAccess p btcdRV64NextBase btcdRV64Next.size
  /-- The runtime stack guard is readable. -/
  guard : DataAccess p.readable (r 27 + 16) 8
  /-- The frame can save its return address. -/
  spill : DataAccess p.writable (frame (r 2)) 8
  /-- The return can reload the saved word. -/
  link : DataAccess p.readable (frame (r 2)) 8
  /-- The tokenizer fits in a readable range. -/
  read : Span p.readable (r 10) 88
  /-- The tokenizer is aligned for word loads. -/
  aligned : (r 10).toNat % 8 = 0

private theorem checkSpill (r cur : Nat → Word) (m : Memory) (post : State → Prop)
    (sp : cur 2 = frame (r 2)) (g : cur 27 = r 27) (ptr : cur 10 = r 10)
    (saved : Text.Mapped btcdRV64NextBase btcdRV64Next (store64 m (frame (r 2)) (r 1)))
    (obj : Apart (frame (r 2)) (r 10) 88)
    (access : EntryAccess p r)
    (write : ¬Stopped m (r 10) → DataAccess p.writable (r 10 + 32) 4)
    (stop : Stopped m (r 10) → ∀ cur : Nat → Word,
      cur 2 = frame (r 2) → cur 27 = r 27 →
      post ⟨btcdRV64NextBase + 52, cur, store64 m (frame (r 2)) (r 1)⟩)
    (lookup : ¬Stopped m (r 10) → ∀ cur : Nat → Word, cur 2 = frame (r 2) →
      cur 10 = r 10 → cur 27 = r 27 →
      CheckedArrives p ⟨btcdRV64NextBase + 74, cur, advanced r m⟩ post) :
    CheckedArrives p ⟨btcdRV64NextBase + 30, cur, store64 m (frame (r 2)) (r 1)⟩ post := by
  have ex := access.text
  have err := read_after_spill m _ (r 10 + 72) (r 1) 8 (obj.field 72 8 (by decide))
  have cursor := read_after_spill m _ (r 10 + 28) (r 1) 4 (obj.field 28 4 (by decide))
  have len := read_after_spill m _ (r 10 + 8) (r 1) 8 (obj.field 8 8 (by decide))
  have ord := read_after_spill m _ (r 10 + 32) (r 1) 4 (obj.field 32 4 (by decide))
  rv_block saved
  rw [ptr, err]
  refine ⟨Spend.rvSlot access.read access.aligned (by decide) (by decide) (by decide), ?_⟩
  by_cases nonnil : readLE m (r 10 + 72) 8 ≠ 0
  · rw [ite_eq_left (bne_iff_ne.mpr nonnil)]
    refine ⟨_, .refl, ?_⟩
    apply stop (.inl nonnil)
    · exact sp
    · exact g
  rw [ite_eq_right (fun h => nonnil (bne_iff_ne.mp h))]
  rv_block saved
  rw [ptr]
  iterate 2
    refine ⟨Spend.rvSlot access.read access.aligned (by decide) (by decide) (by decide), ?_⟩
  simp only [cursor, len, decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  by_cases more : signed32 (readLE m (r 10 + 28) 4) < signed32 (readLE m (r 10 + 8) 8)
  · have active : ¬Stopped m (r 10) := by
      rintro (h | h)
      · exact nonnil h
      · exact Int.not_le.mpr more h
    unfold signed32 at more
    rw [ite_eq_left more]
    rv_block saved
    rw [ptr, ord]
    refine ⟨Spend.rvSlot access.read access.aligned (by decide) (by decide) (by decide),
      write active, ?_⟩
    apply lookup active
    · exact sp
    · exact ptr
    · exact g
  · have h := Int.le_of_not_gt more
    unfold signed32 at more
    rw [ite_eq_right more]
    refine ⟨_, .refl, ?_⟩
    apply stop (.inr h)
    · exact sp
    · exact g

/-- The linked entry reaches either the false-return epilogue or the
live lookup with the ordinal advanced. A continuation can stop before
calling an external helper. -/
theorem checked_of_lookup (r : Nat → Word) (m : Memory) (post : State → Prop)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (access : EntryAccess p r)
    (write : ¬Stopped m (r 10) → DataAccess p.writable (r 10 + 32) 4)
    (stop : Stopped m (r 10) → ∀ cur : Nat → Word,
      cur 2 = frame (r 2) → cur 27 = r 27 →
      post ⟨btcdRV64NextBase + 52, cur, store64 m (frame (r 2)) (r 1)⟩)
    (lookup : ¬Stopped m (r 10) → ∀ cur : Nat → Word, cur 2 = frame (r 2) →
      cur 10 = r 10 → cur 27 = r 27 →
      CheckedArrives p ⟨btcdRV64NextBase + 74, cur, advanced r m⟩ post) :
    CheckedArrives p ⟨btcdRV64NextBase, r, m⟩ post := by
  have ex := access.text
  have saved : Text.Mapped btcdRV64NextBase btcdRV64Next
      (store64 m (frame (r 2)) (r 1)) := mapped.afterStore 8 (r 1) code
  rv_block mapped
  refine ⟨access.guard, ?_⟩
  rw [ite_eq_left (decide_eq_true stack)]
  rv_block mapped
  refine ⟨access.spill, ?_⟩
  rv_block saved
  rw [← frame, store64_twice]
  refine ⟨access.spill, ?_⟩
  apply checkSpill r _ m post _ _ _ saved obj access write stop lookup <;> rfl

private theorem back (r cur : Nat → Word) (m : Memory) (access : EntryAccess p r)
    (saved : Text.Mapped btcdRV64NextBase btcdRV64Next (store64 m (frame (r 2)) (r 1)))
    (aligned : r 1 &&& ~~~1 = r 1)
    (sp : cur 2 = frame (r 2)) (g : cur 27 = r 27) :
    RunToRet (some p) ⟨btcdRV64NextBase + 52, cur, store64 m (frame (r 2)) (r 1)⟩
      (ReturnedFalse r m) := by
  have ex : Need (some p) (fun p => TextAccess p btcdRV64NextBase btcdRV64Next.size) :=
    Need.some.mpr access.text
  have restore : frame (r 2) + 104 = r 2 := by
    unfold frame
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  rv_block saved
  rw [sp, readLE_store64, aligned, restore]
  exact ⟨access.link, rfl, rfl, rfl, g, rfl, rfl⟩

/-- At exhaustion or after an error the linked tokenizer returns zero
with all fetches and accesses checked. The only store is the saved link. -/
theorem checked_stopped (r : Nat → Word) (m : Memory) (access : EntryAccess p r)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1) (done : Stopped m (r 10)) :
    Returns p ⟨btcdRV64NextBase, r, m⟩ (ReturnedFalse r m) := by
  suffices h : CheckedArrives p ⟨btcdRV64NextBase, r, m⟩
      (fun s => Returns p s (ReturnedFalse r m)) by
    obtain ⟨_, path, rest⟩ := h
    exact Returns.prepend path rest
  apply checked_of_lookup r m _ mapped stack code obj access (fun active => (active done).elim)
  · intro _ cur sp g
    exact back r cur m access (mapped.afterStore 8 (r 1) code) aligned sp g
  · intro active
    exact (active done).elim

end BtcLean.Impl.ISA.RV64.Next
