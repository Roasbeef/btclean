import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.PieceCopy

/-!
  # Reads after stores and calls

  The memory of a run is a chain of stores on top of an older memory. A read
  skips every store to another range. It takes its value from the first store
  that covers it.

  Checked claims:
  * A read of a range apart from a store or from all changes of a call gives
    the older value.
  * A read inside the range of a store gives the matching bits of the stored
    word.
  * Stores and calls inside listed ranges change only those ranges.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap start : Memory} {x o o' a b v : Word} {n w s t i : Nat} {r q : Word × Nat}
  {rs qs : List (Word × Nat)}

/-- A store to another range does not matter. -/
theorem read_miss (h : Apart (b, w) (a, n)) (m : Memory) (v : Word) :
    readLE (storeLE w m b v) a n = readLE m a n := h.reads.read_store m v

/-- Changes elsewhere do not matter. -/
theorem read_changes (c : Changes rs m heap) (h : Clear rs a n) :
    readLE heap a n = readLE m a n := c.read h

/-- No range is a clear list. -/
theorem clear_nil : Clear [] a n := fun _ mem => by cases mem

/-- One more apart range. -/
theorem clear_cons (h : Apart r (a, n)) (k : Clear rs a n) : Clear (r :: rs) a n := by
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h.reads
  · exact k q mem

/-- The same read at an equal distance. -/
theorem read_equal (ha : At x o a) (hb : At x o' b) (same : o = o') (h : readLE m b n = v) :
    readLE m a n = v := by
  rw [show a = x + o from ha, same, ← show b = x + o' from hb, h]

/-- The same read at an address that is written in another way. -/
theorem read_same (ha : At x o a) (hb : At x o' b) (same : Nat.beq o.toNat o'.toNat = true)
    (h : readLE m b n = v) : readLE m a n = v := by
  rw [show a = x + o from ha, BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true same),
    ← show b = x + o' from hb, h]

/-- The bits of a loaded word. -/
theorem readLE_bit (m : Memory) (a : Word) (small : w ≤ 8) (i : Nat) :
    (readLE m a w).getLsbD i = (decide (i < 8 * w) && (m (a + word (i / 8))).getLsbD (i % 8)) := by
  by_cases lt : i < 8 * w
  · rw [decide_eq_true lt, Bool.true_and, ← readLE_byte m a small (show i / 8 < w by omega)]
    simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      decide_eq_true (show i % 8 < 8 by omega), Bool.true_and, Nat.div_add_mod]
  · rw [decide_eq_false lt, Bool.false_and]
    clear small
    induction w with
    | zero => exact BitVec.getLsbD_zero
    | succ w ih =>
      rw [readLE, BitVec.getLsbD_or, ih (by omega), Bool.false_or, BitVec.getLsbD_shiftLeft]
      by_cases long : i < 64
      · rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_of_ge _ _ (show 8 ≤ i - 8 * w by omega), Bool.and_false, Bool.and_false]
      · simp [long]

/-- The literal checks for a read inside a store: `s` is the first bit and
`t` the number of bits. -/
def within (o o' : Word) (n w s t : Nat) : Bool :=
  inside o o' n w && Nat.ble w 8 && Nat.beq (8 * (o - o').toNat) s && Nat.beq (8 * n) t

/-- A read inside the range of a store. -/
theorem read_within (ha : At x o a) (hb : At x o' b) (h : within o o' n w s t = true) (m : Memory)
    (v : Word) : readLE (storeLE w m b v) a n = ((v >>> s).setWidth t).setWidth 64 := by
  simp only [within, Bool.and_eq_true, inside] at h
  have fit := Nat.le_of_ble_eq_true h.1.1.1
  have small := Nat.le_of_ble_eq_true h.1.1.2
  obtain rfl := Nat.eq_of_beq_eq_true h.1.2
  obtain rfl := Nat.eq_of_beq_eq_true h.2
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [readLE_bit _ _ (by omega)]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, decide_eq_true lt, Bool.true_and]
  by_cases low : i < 8 * n
  · rw [decide_eq_true low, Bool.true_and, Bool.true_and]
    have dist : (a + word (i / 8) - b).toNat = (o - o').toNat + i / 8 := by
      rw [show a = x + o from ha, show b = x + o' from hb]
      have eq : x + o + word (i / 8) - (x + o') = o - o' + word (i / 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub]
        omega
      rw [eq, BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    rw [storeLE, dist, ite_eq_left (by omega), BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, decide_eq_true (by omega : i % 8 < 8), Bool.true_and]
    congr 1
    omega
  · simp [low]

/-- A whole word. -/
theorem read_eight (m : Memory) (a v : Word) : readLE (storeLE 8 m a v) a 8 = v :=
  (read_within (s := 0) (t := 64) .base .base (by decide) m v).trans (by simp)

/-- A read of a store's own bytes. -/
theorem read_own (m : Memory) (a v : Word) (h : Nat.ble n 8 = true)
    (bits : Nat.beq (8 * n) t = true) :
    readLE (storeLE n m a v) a n = ((v >>> 0).setWidth t).setWidth 64 := by
  refine read_within (s := 0) .base .base ?_ m v
  simp only [within, inside, BitVec.sub_self, bits, h, Bool.and_true, Bool.and_eq_true]
  exact ⟨Nat.ble_eq_true_of_le (by simp), rfl⟩

/-- Four bytes. -/
theorem read_four (m : Memory) (a v : Word) :
    readLE (storeLE 4 m a v) a 4 = (v.setWidth 32).setWidth 64 :=
  (read_within (s := 0) (t := 32) .base .base (by decide) m v).trans (by simp)

/-- Two bytes. -/
theorem read_two (m : Memory) (a v : Word) :
    readLE (storeLE 2 m a v) a 2 = (v.setWidth 16).setWidth 64 :=
  (read_within (s := 0) (t := 16) .base .base (by decide) m v).trans (by simp)

/-- One byte. -/
theorem read_one (m : Memory) (a v : Word) :
    readLE (storeLE 1 m a v) a 1 = (v.setWidth 8).setWidth 64 :=
  (read_within (s := 0) (t := 8) .base .base (by decide) m v).trans (by simp)

/-- A store inside a listed range. -/
theorem changes_store (h : Changes rs start m) (part : Part (a, w) r) (mem : r ∈ rs) (v : Word) :
    Changes rs start (storeLE w m a v) := by
  refine h.trans fun x gap => ite_eq_right fun hit => ?_
  exact outside_iff.mp gap r mem (part x hit)

/-- A call that changes only parts of listed ranges. -/
theorem changes_call (h : Changes rs start m) (c : Changes qs m heap)
    (inside : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) : Changes rs start heap := h.trans (c.parts inside)

/-- No range needs a cover. -/
theorem parts_nil : ∀ q ∈ ([] : List (Word × Nat)), ∃ r ∈ rs, Part q r := fun _ mem => by cases mem

/-- One more range with its cover. -/
theorem parts_cons (part : Part q r) (mem : r ∈ rs) (k : ∀ q ∈ qs, ∃ r ∈ rs, Part q r) :
    ∀ z ∈ q :: qs, ∃ r ∈ rs, Part z r := by
  intro z own
  rcases List.mem_cons.mp own with rfl | own
  · exact ⟨r, mem, part⟩
  · exact k z own

/-- An entry of a list. -/
theorem mem_pick {l : List (Word × Nat)} (i : Nat) (h : l[i]? = some r) : r ∈ l :=
  List.mem_of_getElem? h

end BtcLean.Impl.ISA.Symbolic
