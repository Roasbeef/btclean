import BtcLean.Impl.ISA.Changes

/-!
  # A copy made of a few wide moves

  Compilers copy a short object with overlapping words instead of a byte
  loop. Each move copies some bytes, and together they cover the object.
  This predicate records which bytes have arrived.

  Checked claims:
  * One more move of up to eight bytes adds its bytes.
  * A copy that covers the object gives the destination its byte slice.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Of the `n` bytes at `src` those with `done` have been copied to `dst`
since the memory `m`. -/
structure PieceCopy (m heap : Memory) (dst src : Word) (n : Nat) (done : Nat → Prop) : Prop where
  /-- Only the destination has changed. -/
  changes : Changes [(dst, n)] m heap
  /-- The copied bytes. -/
  bytes : ∀ j < n, done j → heap (dst + word j) = m (src + word j)

variable {m heap : Memory} {dst src a : Word} {n w o i : Nat} {done : Nat → Prop}

/-- A byte of a loaded word. -/
theorem readLE_byte (m : Memory) (a : Word) (small : w ≤ 8) (lt : i < w) :
    ((readLE m a w) >>> (8 * i)).truncate 8 = m (a + word i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  interval_cases w <;> interval_cases i <;> interval_cases b <;> simp [readLE, word]

/-- A half word fits in the low half of a register. -/
theorem readLE_half (m : Memory) (a : Word) :
    ((readLE m a 4).setWidth 32).setWidth 64 = readLE m a 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, readLE]
    grind

/-- Nothing has been copied yet. -/
theorem PieceCopy.start : PieceCopy m m dst src n fun _ => False := ⟨.refl, by simp⟩

/-- One move adds its bytes. -/
theorem PieceCopy.move (h : PieceCopy m heap dst src n done) (apart : DisjointRead dst n src n)
    (small : w ≤ 8) (fit : o + w ≤ n) (short : n < 2 ^ 64) :
    PieceCopy m (storeLE w heap (dst + word o) (readLE heap (src + word o) w)) dst src n
      (fun j => done j ∨ o ≤ j ∧ j < o + w) := by
  refine ⟨h.changes.trans (.store (List.mem_singleton.mpr rfl) fit rfl _ _), fun j lt some => ?_⟩
  have at_ : (dst + word j - (dst + word o)).toNat = (2 ^ 64 - o + j) % 2 ^ 64 := by
    rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, word, word, BitVec.toNat_sub,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  simp only [storeLE, at_]
  by_cases inside : o ≤ j ∧ j < o + w
  · have : (2 ^ 64 - o + j) % 2 ^ 64 = j - o := by omega
    rw [this, ite_eq_left (by omega), readLE_byte _ _ small (by omega), word, word,
      BitVec.add_assoc, ← BitVec.ofNat_add, show o + (j - o) = j by omega]
    exact h.changes.byte (Clear.single apart) lt
  · rw [ite_eq_right (by omega)]
    exact h.bytes j lt (some.resolve_right inside)

/-- The same with the offset as a word. -/
theorem PieceCopy.moveAt (h : PieceCopy m heap dst src n done) (apart : DisjointRead dst n src n)
    (short : n < 2 ^ 64) (small : w ≤ 8) (o : Word) (fit : o.toNat + w ≤ n) :
    PieceCopy m (storeLE w heap (dst + o) (readLE heap (src + o) w)) dst src n
      (fun j => done j ∨ o.toNat ≤ j ∧ j < o.toNat + w) := by
  simpa [word] using h.move apart small fit short

/-- The same at the start of the object. -/
theorem PieceCopy.moveTop (h : PieceCopy m heap dst src n done) (apart : DisjointRead dst n src n)
    (short : n < 2 ^ 64) (small : w ≤ 8) (fit : (0 : Word).toNat + w ≤ n) :
    PieceCopy m (storeLE w heap dst (readLE heap src w)) dst src n
      (fun j => done j ∨ (0 : Word).toNat ≤ j ∧ j < (0 : Word).toNat + w) := by
  simpa using h.moveAt apart short small 0 fit

/-- The moves may cover every byte of the object. -/
theorem PieceCopy.all (h : PieceCopy m heap dst src n done) (all : ∀ j < n, done j) :
    PieceCopy m heap dst src n fun _ => True :=
  ⟨h.changes, fun j lt _ => h.bytes j lt (all j lt)⟩

/-- A copy that covers the object is a copy of the byte slice. -/
theorem PieceCopy.argument (h : PieceCopy m heap dst src n fun _ => True)
    (short : n < 2 ^ 64) :
    ShaReply.argument heap dst (word n) = ShaReply.argument m src (word n) := by
  unfold ShaReply.argument
  congr 1
  funext j
  have lt := j.isLt
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt short] at lt
  rw [h.bytes j.val lt trivial]

end BtcLean.Impl.ISA
