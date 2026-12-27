import BtcLean.Impl.ISA.RV64.Chain.Go.ViewAt

/-!
  # An array of words that changes

  Checked claims:
  * `Slots.same`, `Slots.copy`, `zeros_slot`: the elements of an array that
    does not change, of a copy, and of a cleared array.
  * `word_owned`: the program may write each element.
  * `words_part`, `words_shown`, `words_owned`: the first elements of an array.
  * `Slots.put`, `Slots.push`: a store changes one element or adds one.
  * `Slots.grow`: the array of a slice that has become longer.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic

/-- The first `n` words of the array at `p` are `f 0`, `f 1` and so on. -/
def Slots (m : Memory) (p : Word) (n : Nat) (f : Nat → Word) : Prop :=
  ∀ k < n, readLE m (p + BitVec.ofNat 64 (8 * k)) 8 = f k

variable {m heap : Memory} {p a : Word} {n i : Nat} {f g : Nat → Word}

/-- Unchanged memory keeps the elements. -/
theorem Slots.same (h : Slots m p n f) (same : Same (p, 8 * n) m heap) : Slots heap p n f :=
  fun k lt => (same.read (word_part _ lt)).trans (h k lt)

/-- The same elements under other names. -/
theorem Slots.of (h : Slots m p n f) (eq : ∀ k < n, f k = g k) : Slots m p n g :=
  fun k lt => (h k lt).trans (eq k lt)

/-- Fewer elements. -/
theorem Slots.less (h : Slots m p n f) (le : i ≤ n) : Slots m p i f :=
  fun k lt => h k (by omega)

/-- A copy has the same elements. -/
theorem Slots.copy (h : Slots m a n f) (copy : Copy m heap p a (8 * n)) : Slots heap p n f :=
  fun k lt => (read_copied fun j low => by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copy _ (by omega)).trans (h k lt)

/-- An element of an array that the program may write. -/
theorem word_owned {read write : Word → Prop} (h : Owned read write 8 (a, 8 * n)) (lt : i < n) :
    Owned read write 8 (a + BitVec.ofNat 64 (8 * i), 8) :=
  ⟨word_shown h.toShown lt, h.write.field _ _ (by dsimp only; omega)⟩

/-- The first elements of an array. -/
theorem words_part (a : Word) (le : i ≤ n) : Part (a, 8 * i) (a, 8 * n) := fun _ hit =>
  lt_of_lt_of_le hit (Nat.mul_le_mul_left 8 le)

/-- They can be read. -/
theorem words_shown {read : Word → Prop} (h : Shown read 8 (a, 8 * n)) (le : i ≤ n) :
    Shown read 8 (a, 8 * i) :=
  ⟨h.aligned, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 le) _) h.read.1, fun k lt =>
    h.read.2 k (lt_of_lt_of_le lt (Nat.mul_le_mul_left 8 le))⟩

/-- The program may write them if it may write the array. -/
theorem words_owned {read write : Word → Prop} (h : Owned read write 8 (a, 8 * n)) (le : i ≤ n) :
    Owned read write 8 (a, 8 * i) :=
  ⟨words_shown h.toShown le, le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 le) _) h.write.1,
    fun k lt => h.write.2 k (lt_of_lt_of_le lt (Nat.mul_le_mul_left 8 le))⟩

/-- Two elements of an array do not overlap. -/
theorem slots_apart {k : Nat} (lt : k < n) (lt' : i < n) (small : 8 * n < 2 ^ 64) (ne : k ≠ i) :
    Apart (p + BitVec.ofNat 64 (8 * i), 8) (p + BitVec.ofNat 64 (8 * k), 8) := fun x one two => by
  have one : (x - (p + BitVec.ofNat 64 (8 * i))).toNat < 8 := one
  have two : (x - (p + BitVec.ofNat 64 (8 * k))).toNat < 8 := two
  bv_omega

/-- A store changes one element. -/
theorem Slots.put (h : Slots m p n f) (lt : i < n) (small : 8 * n < 2 ^ 64) (w : Word) :
    Slots (storeLE 8 m (p + BitVec.ofNat 64 (8 * i)) w) p n fun k => if k = i then w else f k := by
  intro k low
  dsimp only
  split_ifs with eq
  · rw [eq]
    exact read_eight ..
  · exact ((same_store same_refl (slots_apart low lt small eq) w).read
      fun _ hit => hit).trans (h k low)

/-- A store behind the last element adds one. -/
theorem Slots.push (h : Slots m p n f) (small : 8 * (n + 1) < 2 ^ 64) :
    Slots (storeLE 8 m (p + BitVec.ofNat 64 (8 * n)) (f n)) p (n + 1) f := by
  intro k low
  rcases Nat.lt_succ_iff_lt_or_eq.mp low with lt | rfl
  · exact ((same_store same_refl (slots_apart low (Nat.lt_succ_self n) small lt.ne) _).read
      fun _ hit => hit).trans (h k lt)
  · exact read_eight ..

/-- The elements of cleared memory are zero. -/
theorem zeros_slot {k : Nat} (h : Zeros m p (8 * n)) (lt : k < n) :
    readLE m (p + BitVec.ofNat 64 (8 * k)) 8 = 0#64 := by
  have part : Zeros m (p + BitVec.ofNat 64 (8 * k)) 8 := fun i low => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)
  exact read_zeros part .base .base (by decide)

/-- An element above the first `i` ones does not overlap them. -/
theorem slot_above {k : Nat} (lt : k < n) (le : i ≤ k) (small : 8 * n < 2 ^ 64) :
    Apart (p + BitVec.ofNat 64 (8 * k), 8) (p, 8 * i) := fun x one two => by
  have one : (x - (p + BitVec.ofNat 64 (8 * k))).toNat < 8 := one
  have two : (x - p).toNat < 8 * i := two
  bv_omega

/-- A cleared array that gets the elements of a shorter one. -/
theorem Slots.grow {old : Memory} (h : Slots old a i f) (copy : Copy m heap p a (8 * i))
    (same : Same (a, 8 * i) old m) (zeros : Zeros m p (8 * n)) (zero : ∀ k, i ≤ k → f k = 0#64)
    (rest : ∀ k < n, i ≤ k → Same (p + BitVec.ofNat 64 (8 * k), 8) m heap) : Slots heap p n f := by
  intro k lt
  by_cases low : k < i
  · exact (h.same same).copy copy k low
  · rw [zero k (by omega), ← zeros_slot zeros lt]
    exact (rest k lt (by omega)).read fun _ hit => hit

end BtcLean.Impl.ISA.RV64.Go
