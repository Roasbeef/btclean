import BtcLean.Impl.ISA.X86.Next
import BtcLean.Impl.ISA.Spend.Entry

/-!
  # Checked access on entry to the x86-64 tokenizer

  The stopped branch only writes the saved frame pointer. A live
  receiver also needs permission to increment its opcode ordinal.

  Checked claims:
  * The linked entry reaches the stopped epilogue or live lookup.
  * Exhaustion or a previous error returns zero through a checked RET.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 storeLE Apart read_after_spill
  readLE_store64 readLE_store32 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (Stopped signed32)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 16384

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions}

/-- Permissions for the code, guard, saved BP, caller link and receiver.
Exhaustion does not require a writable receiver. -/
structure EntryAccess (p : Permissions) (r : Nat → Word) : Prop where
  /-- The linked tokenizer is executable. -/
  text : UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size
  /-- The runtime stack guard is readable. -/
  guard : UserSpan p.readable (r 14 + 16) 8
  /-- The prologue can save the caller's frame pointer. -/
  spill : UserSpan p.writable (r 4 - 8) 8
  /-- The epilogue can reload the saved frame pointer. -/
  saved : UserSpan p.readable (r 4 - 8) 8
  /-- RET can read the link. -/
  link : UserSpan p.readable (r 4) 8
  /-- The tokenizer fits in readable memory. -/
  read : UserSpan p.readable (r 0) 88

/-- The linked entry reaches either the false-return epilogue or the
live lookup with the ordinal advanced. A continuation can stop before
calling an external helper. -/
theorem checked_of_lookup (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (post : State → Prop)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (access : EntryAccess p r)
    (write : ¬Stopped m (r 0) → UserSpan p.writable (r 0 + 32) 4)
    (stop : Stopped m (r 0) → ∀ (cur : Nat → Word) (flags : Flags),
      cur 4 = frame (r 4) → cur 14 = r 14 → cur 46 = r 46 → cur 47 = r 47 →
      post ⟨btcdAMD64NextBase + 37, cur, flags, store64 m (r 4 - 8) (r 5), fs⟩)
    (lookup : ¬Stopped m (r 0) → ∀ (cur : Nat → Word) (flags : Flags),
      cur 4 = frame (r 4) → cur 5 = r 4 - 8 → cur 0 = r 0 → cur 14 = r 14 →
      cur 46 = r 46 → cur 47 = r 47 →
      CheckedArrives p ⟨btcdAMD64NextBase + 48, cur, flags, advanced r m, fs⟩ post) :
    CheckedArrives p ⟨btcdAMD64NextBase, r, f, m, fs⟩ post := by
  have ex := access.text
  have saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 - 8) (r 5)) :=
    mapped.afterStore 8 (r 5) code
  have err := read_after_spill m _ (r 0 + 72) (r 5) 8 (obj.field 72 8 (by decide))
  have cursor := read_after_spill m _ (r 0 + 28) (r 5) 4 (obj.field 28 4 (by decide))
  have len := read_after_spill m _ (r 0 + 8) (r 5) 8 (obj.field 8 8 (by decide))
  have ord := read_after_spill m _ (r 0 + 32) (r 5) 4 (obj.field 32 4 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨access.guard, ?_⟩
  have ne : r 4 ≠ readLE m (r 14 + 16) 8 := by
    intro h
    rw [h] at stack
    exact Nat.lt_irrefl _ stack
  simp only [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt stack)), Bool.false_or,
    beq_iff_eq, ite_eq_right ne]
  x86_block mapped
  refine ⟨access.spill, ?_⟩
  x86_block saved
  simp only [zeroAdd, err]
  refine ⟨Spend.xSlot access.read (by decide), ?_⟩
  by_cases nonnil : readLE m (r 0 + 72) 8 ≠ 0
  · rw [ite_eq_left (show (!(readLE m (r 0 + 72) 8 == 0)) = true by simp only [Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, nonnil, not_false_eq_true])]
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    apply stop (.inl nonnil) <;> rfl
  have empty := not_not.mp nonnil
  simp only [empty, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block saved
  simp only [zeroAdd, cursor, len]
  iterate 2 refine ⟨Spend.xSlot access.read (by decide), ?_⟩
  by_cases more : signed32 (readLE m (r 0 + 28) 4) < signed32 (readLE m (r 0 + 8) 8)
  · have active : ¬Stopped m (r 0) := by
      rintro (h | h)
      · exact nonnil h
      · exact Int.not_le.mpr more h
    unfold signed32 at more
    rw [ite_eq_left (decide_eq_true more)]
    x86_block saved
    simp only [zeroAdd, ord]
    refine ⟨⟨Spend.xSlot access.read (by decide), write active⟩, ?_⟩
    apply lookup active <;> rfl
  · have h := Int.le_of_not_gt more
    unfold signed32 at more
    rw [ite_eq_right (fun h => more (of_decide_eq_true h))]
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    apply stop (.inr h) <;> rfl

private theorem back (r cur : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (access : EntryAccess p r)
    (saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 - 8) (r 5)))
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (sp : cur 4 = frame (r 4)) (g : cur 14 = r 14) (lo : cur 46 = r 46)
    (hi : cur 47 = r 47) :
    RunToRet (some p) ⟨btcdAMD64NextBase + 37, cur, f, store64 m (r 4 - 8) (r 5), fs⟩
      (ReturnedFalse r m fs) := by
  have ex : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64NextBase btcdAMD64Next.size) :=
    Need.some.mpr access.text
  have clear : Apart (r 4 - 8) (r 4) 8 := by
    have slot : Apart (r 4 - 8 + 0#64) (r 4 - 8 + 8) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero, BitVec.sub_add_cancel] at slot
    exact slot
  have ra := read_after_spill m _ _ (r 5) 8 clear
  x86_block saved
  simp only [sp, frame, ← BitVec.add_assoc, BitVec.sub_add_cancel, ra, readLE_store64]
  refine ⟨access.saved, access.link, canonical, ?_⟩
  unfold ReturnedFalse
  dsimp only
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, lo, hi, g, true_and]

/-- When the tokenizer is exhausted or has an error, it returns
zero through the original link and only saves the frame pointer. -/
theorem checked_stopped (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (access : EntryAccess p r) (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) (done : Stopped m (r 0)) :
    Returns p ⟨btcdAMD64NextBase, r, f, m, fs⟩ (ReturnedFalse r m fs) := by
  suffices h : CheckedArrives p ⟨btcdAMD64NextBase, r, f, m, fs⟩
      (fun s => Returns p s (ReturnedFalse r m fs)) by
    obtain ⟨_, _, path, rest⟩ := h
    exact Returns.prepend path rest
  apply checked_of_lookup r f m fs _ mapped stack code obj access (fun active => (active done).elim)
  · intro _ cur flags sp g lo hi
    exact back r cur flags m fs access (mapped.afterStore 8 (r 5) code) canonical sp g lo hi
  · intro active
    exact (active done).elim

end BtcLean.Impl.ISA.X86.Next
