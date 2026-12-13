import BtcLean.Impl.ISA.RV64.Tactic
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.Btcd.RiscV.Tokenizer

/-!
  # Entry to the linked RV64 fork tokenizer

  The fork retains the same Go struct fields for the cursor, error and
  ordinal as the release. The frame and linked code differ.

  Checked claims:
  * A prior error or exhaustion gives a finite false return on the
    sufficient-stack path. The frame spill is the only write.
  * Otherwise execution continues to lookup after incrementing the
    ordinal modulo 2^32. The call can be proved from that point.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (Stopped signed32 successor_low)
open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 8192

/-- The fork saves the return address at the bottom of its 104-byte frame. -/
def frame (sp : Word) : Word := sp + (-104)

/-- The stopped path restores the stack, return address and goroutine, returns
zero and leaves only the saved return PC in memory. -/
def ReturnedFalse (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 1 = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
  t.regs 10 = 0 ∧ t.mem = store64 m (frame (r 2)) (r 1)

/-- The live path stores the saved PC and increments the opcode ordinal. -/
def advanced (r : Nat → Word) (m : Memory) : Memory :=
  let ordinal := ((readLE m (r 10 + 32) 4).truncate 32).signExtend 64
  storeLE 4 (store64 m (frame (r 2)) (r 1)) (r 10 + 32) (ordinal + 1)

private theorem restore (sp : Word) : frame sp + 104 = sp := by
  unfold frame
  rw [BitVec.add_assoc]
  exact BitVec.add_zero sp

private theorem finish {r : Nat → Word} {m : Memory} {post : State → Prop}
    {heap : Memory} (saved : Text.Mapped btcdRV64NextBase btcdRV64Next heap)
    (word : readLE heap (frame (r 2)) 8 = r 1) (mem : heap = store64 m (frame (r 2)) (r 1))
    (aligned : r 1 &&& ~~~1 = r 1)
    (stop : Stopped m (r 10) → ∀ t, ReturnedFalse r m t → post t)
    (cur : Nat → Word) (sp : cur 2 = frame (r 2)) (g : cur 27 = r 27)
    (h : Stopped m (r 10)) :
    Finishes ⟨btcdRV64NextBase + 52, cur, heap⟩ post := by
  rv_block saved
  rw [sp, word, aligned, restore]
  apply stop h
  exact ⟨rfl, rfl, rfl, g, rfl, mem⟩

private theorem afterSpill (r cur : Nat → Word) (m : Memory) (post : State → Prop)
    (sp : cur 2 = frame (r 2)) (g : cur 27 = r 27) (p : cur 10 = r 10)
    (saved : Text.Mapped btcdRV64NextBase btcdRV64Next (store64 m (frame (r 2)) (r 1)))
    (obj : Apart (frame (r 2)) (r 10) 88)
    (stop : Stopped m (r 10) → ∀ cur : Nat → Word,
      cur 2 = frame (r 2) → cur 27 = r 27 →
      post ⟨btcdRV64NextBase + 52, cur, store64 m (frame (r 2)) (r 1)⟩)
    (lookup : ¬Stopped m (r 10) → ∀ cur : Nat → Word, cur 2 = frame (r 2) →
      cur 10 = r 10 → cur 27 = r 27 →
      Arrives ⟨btcdRV64NextBase + 74, cur, advanced r m⟩ post) :
    Arrives ⟨btcdRV64NextBase + 30, cur, store64 m (frame (r 2)) (r 1)⟩ post := by
  have err := read_after_spill m _ (r 10 + 72) (r 1) 8 (obj.field 72 8 (by decide))
  have cursor := read_after_spill m _ (r 10 + 28) (r 1) 4 (obj.field 28 4 (by decide))
  have len := read_after_spill m _ (r 10 + 8) (r 1) 8 (obj.field 8 8 (by decide))
  have ord := read_after_spill m _ (r 10 + 32) (r 1) 4 (obj.field 32 4 (by decide))
  rv_block saved
  rw [p, err]
  by_cases nonnil : readLE m (r 10 + 72) 8 ≠ 0
  · rw [ite_eq_left (bne_iff_ne.mpr nonnil)]
    refine ⟨_, .refl, ?_⟩
    apply stop (.inl nonnil)
    · exact sp
    · exact g
  rw [ite_eq_right (fun h => nonnil (bne_iff_ne.mp h))]
  rv_block saved
  rw [p]
  simp only [cursor, len, decide_eq_true_eq, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
  by_cases more : signed32 (readLE m (r 10 + 28) 4) < signed32 (readLE m (r 10 + 8) 8)
  · have active : ¬Stopped m (r 10) := by
      rintro (h | h)
      · exact nonnil h
      · exact Int.not_le.mpr more h
    unfold signed32 at more
    rw [ite_eq_left more]
    rv_block saved
    rw [p, ord]
    apply lookup active
    · exact sp
    · exact p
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
theorem arrives_of_lookup (r : Nat → Word) (m : Memory) (post : State → Prop)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (stop : Stopped m (r 10) → ∀ cur : Nat → Word,
      cur 2 = frame (r 2) → cur 27 = r 27 →
      post ⟨btcdRV64NextBase + 52, cur, store64 m (frame (r 2)) (r 1)⟩)
    (lookup : ¬Stopped m (r 10) → ∀ cur : Nat → Word, cur 2 = frame (r 2) →
      cur 10 = r 10 → cur 27 = r 27 →
      Arrives ⟨btcdRV64NextBase + 74, cur, advanced r m⟩ post) :
    Arrives ⟨btcdRV64NextBase, r, m⟩ post := by
  have saved : Text.Mapped btcdRV64NextBase btcdRV64Next
      (store64 m (frame (r 2)) (r 1)) := mapped.afterStore 8 (r 1) code
  rv_block mapped
  rw [ite_eq_left (decide_eq_true stack)]
  rv_block mapped
  rv_block saved
  rw [← frame, store64_twice]
  apply afterSpill r _ m post _ _ _ saved obj stop lookup <;> rfl

/-- A prior error or exhausted signed cursor gives a finite false return.
Otherwise Next proceeds to lookup with the receiver intact and the ordinal
advanced, so a proof from lookup suffices for the whole call. -/
theorem returns_of_lookup (r : Nat → Word) (m : Memory) (post : State → Prop)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1)
    (stop : Stopped m (r 10) → ∀ t, ReturnedFalse r m t → post t)
    (lookup : ¬Stopped m (r 10) → ∀ cur : Nat → Word, cur 2 = frame (r 2) →
      cur 10 = r 10 → cur 27 = r 27 →
      Finishes ⟨btcdRV64NextBase + 74, cur, advanced r m⟩ post) :
    Finishes ⟨btcdRV64NextBase, r, m⟩ post := by
  have saved : Text.Mapped btcdRV64NextBase btcdRV64Next
      (store64 m (frame (r 2)) (r 1)) := mapped.afterStore 8 (r 1) code
  suffices run : Arrives ⟨btcdRV64NextBase, r, m⟩ (fun s => Finishes s post) by
    obtain ⟨_, path, tail⟩ := run
    exact Finishes.prepend path tail
  apply arrives_of_lookup r m _ mapped stack code obj _ _
  · intro h cur sp g
    exact finish saved (readLE_store64 ..) rfl aligned stop cur sp g h
  · intro h cur sp p g
    exact ⟨_, .refl, lookup h cur sp p g⟩

/-- A previously failed or exhausted tokenizer returns zero with the receiver
unchanged and the caller's PC, stack pointer and goroutine restored. -/
theorem returns_false_of_stopped (r : Nat → Word) (m : Memory)
    (mapped : Text.Mapped btcdRV64NextBase btcdRV64Next m)
    (stack : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (code : Apart (frame (r 2)) btcdRV64NextBase btcdRV64Next.size)
    (obj : Apart (frame (r 2)) (r 10) 88)
    (aligned : r 1 &&& ~~~1 = r 1) (done : Stopped m (r 10)) :
    Finishes ⟨btcdRV64NextBase, r, m⟩ (ReturnedFalse r m) :=
  returns_of_lookup r m _ mapped stack code obj aligned (fun _ _ h => h)
    (fun active => (active done).elim)

/-- The live lookup sees the previous ordinal plus one modulo 2^32. -/
theorem advanced_ordinal (r : Nat → Word) (m : Memory) :
    (readLE (advanced r m) (r 10 + 32) 4).truncate 32 =
      (readLE m (r 10 + 32) 4).truncate 32 + 1 := by
  rw [advanced, readLE_store32, successor_low]

end BtcLean.Impl.ISA.RV64.Next
