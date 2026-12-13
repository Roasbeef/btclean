import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.Btcd.RiscV.Tokenizer

/-!
  # Entry to the linked x86-64 fork tokenizer

  The fork retains the same Go struct fields for the cursor, error and
  ordinal as the release. The frame and linked code differ.

  Checked claims:
  * A prior error or exhaustion gives a finite false return on the
    sufficient-stack path. The frame spill is the only write.
  * Otherwise execution continues to lookup after incrementing the
    ordinal modulo 2^32. The call can be proved from that point.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 storeLE Apart read_after_spill
  readLE_store64 readLE_store32 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (Stopped signed32)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 8192

private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- The address of the local frame after saving RBP and reserving 104 bytes. -/
def frame (sp : Word) : Word := sp - 8 - 104

/-- A stopped call returns zero, restores RBP and pops the original PC.
The only write is the saved frame pointer. -/
def ReturnedFalse (r : Nat → Word) (m : Memory) (fs : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.regs 4 = r 4 + 8 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
  t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
  t.regs 0 = 0 ∧ t.mem = store64 m (r 4 - 8) (r 5)

/-- A live call saves RBP and increments the 32-bit opcode ordinal. -/
def advanced (r : Nat → Word) (m : Memory) : Memory :=
  storeLE 4 (store64 m (r 4 - 8) (r 5)) (r 0 + 32) (readLE m (r 0 + 32) 4 + 1)

private theorem finish {r : Nat → Word} {m : Memory} {post : State → Prop} {fs : Word}
    {heap : Memory} (saved : Mapped btcdAMD64NextBase btcdAMD64Next heap)
    (word : readLE heap (r 4 - 8) 8 = r 5) (mem : heap = store64 m (r 4 - 8) (r 5))
    (ra : readLE heap (r 4) 8 = readLE m (r 4) 8)
    (stop : Stopped m (r 0) → ∀ t, ReturnedFalse r m fs t → post t)
    (cur : Nat → Word) (f : Flags) (sp : cur 4 = frame (r 4)) (g : cur 14 = r 14)
    (low : cur 46 = r 46) (high : cur 47 = r 47) (h : Stopped m (r 0)) :
    Finishes ⟨btcdAMD64NextBase + 37, cur, f, heap, fs⟩ post := by
  x86_block saved
  apply stop h
  unfold ReturnedFalse
  dsimp only [State.pc, State.regs, State.mem, State.fsBase]
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, sp]
  simp only [frame, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  exact ⟨ra, trivial, word, g, trivial, low, high, trivial, mem⟩

/-- The linked entry reaches either the false-return epilogue or the
live lookup with the ordinal advanced. A continuation can stop before
calling an external helper. -/
theorem arrives_of_lookup (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (post : State → Prop)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (stop : Stopped m (r 0) → ∀ (cur : Nat → Word) (flags : Flags),
      cur 4 = frame (r 4) → cur 14 = r 14 → cur 46 = r 46 → cur 47 = r 47 →
      post ⟨btcdAMD64NextBase + 37, cur, flags, store64 m (r 4 - 8) (r 5), fs⟩)
    (lookup : ¬Stopped m (r 0) → ∀ (cur : Nat → Word) (flags : Flags),
      cur 4 = frame (r 4) → cur 5 = r 4 - 8 → cur 0 = r 0 → cur 14 = r 14 →
      cur 46 = r 46 → cur 47 = r 47 →
      Arrives ⟨btcdAMD64NextBase + 48, cur, flags, advanced r m, fs⟩ post) :
    Arrives ⟨btcdAMD64NextBase, r, f, m, fs⟩ post := by
  have saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 - 8) (r 5)) :=
    mapped.afterStore 8 (r 5) code
  have err := read_after_spill m _ (r 0 + 72) (r 5) 8 (obj.field 72 8 (by decide))
  have cursor := read_after_spill m _ (r 0 + 28) (r 5) 4 (obj.field 28 4 (by decide))
  have len := read_after_spill m _ (r 0 + 8) (r 5) 8 (obj.field 8 8 (by decide))
  have ord := read_after_spill m _ (r 0 + 32) (r 5) 4 (obj.field 32 4 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  have ne : r 4 ≠ readLE m (r 14 + 16) 8 := by
    intro h
    rw [h] at stack
    exact Nat.lt_irrefl _ stack
  simp only [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt stack)), Bool.false_or,
    beq_iff_eq, ite_eq_right ne]
  x86_block mapped
  x86_block saved
  simp only [zeroAdd, err]
  by_cases nonnil : readLE m (r 0 + 72) 8 ≠ 0
  · rw [ite_eq_left (show (!(readLE m (r 0 + 72) 8 == 0)) = true by simp only [Bool.not_eq_true',
      beq_eq_false_iff_ne, ne_eq, nonnil, not_false_eq_true])]
    refine ⟨_, .refl, ?_⟩
    apply stop (.inl nonnil) <;> rfl
  have empty := not_not.mp nonnil
  simp only [empty, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block saved
  simp only [zeroAdd, cursor, len]
  by_cases more : signed32 (readLE m (r 0 + 28) 4) < signed32 (readLE m (r 0 + 8) 8)
  · have active : ¬Stopped m (r 0) := by
      rintro (h | h)
      · exact nonnil h
      · exact Int.not_le.mpr more h
    unfold signed32 at more
    rw [ite_eq_left (decide_eq_true more)]
    x86_block saved
    simp only [zeroAdd, ord]
    apply lookup active <;> rfl
  · have h := Int.le_of_not_gt more
    unfold signed32 at more
    rw [ite_eq_right (fun h => more (of_decide_eq_true h))]
    refine ⟨_, .refl, ?_⟩
    apply stop (.inr h) <;> rfl

/-- The error and exhaustion branches return false. On a live cursor,
a proof from lookup after the ordinal increment suffices for the call. -/
theorem returns_of_lookup (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (post : State → Prop)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88)
    (stop : Stopped m (r 0) → ∀ t, ReturnedFalse r m fs t → post t)
    (lookup : ¬Stopped m (r 0) → ∀ (cur : Nat → Word) (flags : Flags),
      cur 4 = frame (r 4) → cur 5 = r 4 - 8 → cur 0 = r 0 → cur 14 = r 14 →
      cur 46 = r 46 → cur 47 = r 47 →
      Finishes ⟨btcdAMD64NextBase + 48, cur, flags, advanced r m, fs⟩ post) :
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ post := by
  have saved : Mapped btcdAMD64NextBase btcdAMD64Next (store64 m (r 4 - 8) (r 5)) :=
    mapped.afterStore 8 (r 5) code
  have clear : Apart (r 4 - 8) (r 4) 8 := by
    have slot : Apart (r 4 - 8 + 0#64) (r 4 - 8 + 8) 8 :=
      DisjointRead.atOffsets _ (by decide)
    rw [BitVec.add_zero, BitVec.sub_add_cancel] at slot
    exact slot
  have ra := read_after_spill m _ _ (r 5) 8 clear
  suffices run : Arrives ⟨btcdAMD64NextBase, r, f, m, fs⟩ (fun s => Finishes s post) by
    obtain ⟨_, path, before, after, steps, ret⟩ := run
    exact ⟨before, after, path.trans steps, ret⟩
  apply arrives_of_lookup r f m fs _ mapped stack code obj _ _
  · intro h cur flags sp g low high
    exact finish saved (readLE_store64 ..) rfl ra stop cur flags sp g low high h
  · intro h cur flags sp bp tok g low high
    exact ⟨_, .refl, lookup h cur flags sp bp tok g low high⟩

/-- After a prior error or exhaustion, the tokenizer returns zero, pops
the original return address and leaves the receiver unchanged. -/
theorem returns_false_of_stopped (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (stack : (readLE m (r 14 + 16) 8).toNat < (r 4).toNat)
    (code : Apart (r 4 - 8) btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Apart (r 4 - 8) (r 0) 88) (done : Stopped m (r 0)) :
    Finishes ⟨btcdAMD64NextBase, r, f, m, fs⟩ (ReturnedFalse r m fs) :=
  returns_of_lookup r f m fs _ mapped stack code obj (fun _ _ h => h)
    (fun active => (active done).elim)

/-- The live lookup sees the previous ordinal plus one modulo 2^32. -/
theorem advanced_ordinal (r : Nat → Word) (m : Memory) :
    (readLE (advanced r m) (r 0 + 32) 4).truncate 32 =
      (readLE m (r 0 + 32) 4).truncate 32 + 1 := by
  rw [advanced, readLE_store32, BitVec.truncate, BitVec.setWidth_add _ _ (by decide)]
  rfl

end BtcLean.Impl.ISA.X86.Next
