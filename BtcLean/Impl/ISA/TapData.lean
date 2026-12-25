import BtcLean.Impl.ISA.RV64.KeyPathFill
import BtcLean.Impl.ISA.ScriptStackOwned

/-!
  # The data that btcd keeps for a Taproot spend

  verifyWitnessProgram allocates an object of 72 bytes for a Taproot spend. It
  holds the slice of the annex, the position of the last OP_CODESEPARATOR, the
  leaf hash, the budget for signatures, and the mark that the spend succeeds.
  The layout is the same on both architectures.

  Checked claims:
  * The stores of verifyWitnessProgram to a new object give its contents before
    a tapscript runs.
  * The stores of the leaf hash keep the other fields.
-/

namespace BtcLean.Impl.ISA.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (slot_four)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (annexStored opened)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The contents of the object at `o` before the leaf hash is known. Without an annex its
slice is zero. -/
structure TapData (m : Memory) (o budget data len cap : Word) : Prop where
  /-- The slice of the annex. -/
  annex : readLE m o 8 = data ∧ readLE m (o + 8) 8 = len ∧ readLE m (o + 16) 8 = cap
  /-- There was no OP_CODESEPARATOR yet. -/
  position : readLE m (o + 24) 4 = 0xffffffff
  /-- The budget for signatures. -/
  budget : readLE m (o + 60) 4 = budget
  /-- The spend has not succeeded yet. -/
  mark : readLE m (o + 64) 1 = 0

variable {m : Memory} {vm o x data len cap a b c : Word}

/-- A store to one field of the object keeps another field. -/
private theorem other (j i : Nat) {k n : Nat} (v : Word) (order : i + n ≤ j ∨ j + k ≤ i)
    (small : i + n ≤ 72 ∧ j + k ≤ 72) :
    readLE (storeLE k m (o + word j) v) (o + word i) n = readLE m (o + word i) n :=
  (ScriptStack.parts_apart o order (by omega)).read_store _ _

/-- The stores to a new object. -/
theorem tapData_opened (zero : ∀ i, i < 72 → m (o + word i) = 0)
    (apart : DisjointRead (vm + 424) 8 o 72) :
    TapData (opened m vm o x) o (x &&& 0xffffffff) 0 0 0 := by
  have clean (i n : Nat) (fits : i + n ≤ 72) : readLE m (o + word i) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have byte := zero (i + n) (by omega)
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc] at byte
      rw [readLE, ih (by omega), word, byte]
      simp
  have start : o + word 0 = o := BitVec.add_zero o
  -- The last store goes to the engine.
  have last (i n : Nat) (fits : i + n ≤ 72) :
      readLE (opened m vm o x) (o + word i) n =
        readLE (storeLE 4 (storeLE 4 m (o + word 24) (-1)) (o + word 60) x) (o + word i) n :=
    (apart.field i n fits).read_store _ _
  have zeros (i n : Nat) (fits : i + n ≤ 24 ∨ 64 ≤ i ∧ i + n ≤ 72) :
      readLE (opened m vm o x) (o + word i) n = 0 := by
    rw [last i n (by omega), other 60 i x (by omega) (by omega),
      other 24 i (-1) (by omega) (by omega), clean i n (by omega)]
  refine ⟨⟨?_, zeros 8 8 (by decide), zeros 16 8 (by decide)⟩, ?_, ?_,
    zeros 64 1 (by decide)⟩
  · have := zeros 0 8 (by decide)
    rwa [start] at this
  · refine (last 24 4 (by decide)).trans ((other 60 24 x (by decide) (by decide)).trans ?_)
    exact (slot_four _ _ _).trans (by decide)
  · exact (last 60 4 (by decide)).trans (slot_four _ _ _)

/-- The stores of the slice of the annex. -/
theorem TapData.stored (h : TapData m o x a b c) :
    TapData (annexStored m o data len cap) o x data len cap := by
  have start : o + word 0 = o := BitVec.add_zero o
  have apart (i n : Nat) (fits : 24 ≤ i ∧ i + n ≤ 72) :
      readLE (annexStored m o data len cap) (o + word i) n = readLE m (o + word i) n := by
    unfold annexStored
    have last := other (m := storeLE 8 (storeLE 8 m (o + word 8) len) (o + word 16) cap) (o := o)
      0 i (k := 8) (n := n) data (by omega) (by omega)
    rw [start] at last
    exact last.trans ((other 16 i cap (by omega) (by omega)).trans
      (other 8 i len (by omega) (by omega)))
  have first (i : Nat) (fits : 8 ≤ i ∧ i + 8 ≤ 72) :
      readLE (annexStored m o data len cap) (o + word i) 8 =
        readLE (storeLE 8 (storeLE 8 m (o + word 8) len) (o + word 16) cap) (o + word i) 8 := by
    unfold annexStored
    have last := other (m := storeLE 8 (storeLE 8 m (o + word 8) len) (o + word 16) cap) (o := o)
      0 i (k := 8) (n := 8) data (by omega) (by omega)
    rwa [start] at last
  exact ⟨⟨Scan.read_eight _ _ _,
      (first 8 (by decide)).trans ((other 16 8 cap (by decide) (by decide)).trans
        (Scan.read_eight _ _ _)), (first 16 (by decide)).trans (Scan.read_eight _ _ _)⟩,
    (apart 24 4 (by decide)).trans h.position, (apart 60 4 (by decide)).trans h.budget,
    (apart 64 1 (by decide)).trans h.mark⟩

/-- The same object in another memory. -/
theorem TapData.kept {heap : Memory} (h : TapData m o x a b c)
    (same : ∀ i n, i + n ≤ 72 → readLE heap (o + word i) n = readLE m (o + word i) n) :
    TapData heap o x a b c := by
  have first := same 0 8 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero o] at first
  exact ⟨⟨first.trans h.annex.1, (same 8 8 (by decide)).trans h.annex.2.1,
    (same 16 8 (by decide)).trans h.annex.2.2⟩, (same 24 4 (by decide)).trans h.position,
    (same 60 4 (by decide)).trans h.budget, (same 64 1 (by decide)).trans h.mark⟩

/-- The memory after the function stored the leaf hash in the object, as four words. -/
def leafStored (m : Memory) (o : Word) (w : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (o + 28) (w 0)) (o + 36) (w 1)) (o + 44) (w 2))
    (o + 52) (w 3)

/-- The other fields of the object do not change. -/
theorem TapData.leaf (h : TapData m o x a b c) (w : Nat → Word) :
    TapData (leafStored m o w) o x a b c := by
  have apart (i n : Nat) (fits : i + n ≤ 28 ∨ 60 ≤ i ∧ i + n ≤ 72) :
      readLE (leafStored m o w) (o + word i) n = readLE m (o + word i) n :=
    (other 52 i _ (by omega) (by omega)).trans ((other 44 i _ (by omega) (by omega)).trans
      ((other 36 i _ (by omega) (by omega)).trans (other 28 i _ (by omega) (by omega))))
  have first := apart 0 8 (by decide)
  rw [show o + word 0 = o from BitVec.add_zero o] at first
  exact ⟨⟨first.trans h.annex.1, (apart 8 8 (by decide)).trans h.annex.2.1,
    (apart 16 8 (by decide)).trans h.annex.2.2⟩, (apart 24 4 (by decide)).trans h.position,
    (apart 60 4 (by decide)).trans h.budget, (apart 64 1 (by decide)).trans h.mark⟩

/-- The object holds the leaf hash. -/
theorem leafStored_words (w : Nat → Word) :
    ∀ i < 4, readLE (leafStored m o w) (o + 28 + word (8 * i)) 8 = w i := by
  intro i lt
  have last (m : Memory) (v : Word) (j : Nat) : readLE (storeLE 8 m (o + word j) v) (o + word j) 8
    = v := Scan.read_eight _ _ _
  interval_cases i
  · rw [show o + 28 + word (8 * 0) = o + word 28 from BitVec.add_zero _]
    exact (other 52 28 _ (by decide) (by decide)).trans ((other 44 28 _ (by decide)
      (by decide)).trans ((other 36 28 _ (by decide) (by decide)).trans (last _ _ 28)))
  · rw [show o + 28 + word (8 * 1) = o + word 36 from BitVec.add_assoc _ _ _]
    exact (other 52 36 _ (by decide) (by decide)).trans ((other 44 36 _ (by decide)
      (by decide)).trans (last _ _ 36))
  · rw [show o + 28 + word (8 * 2) = o + word 44 from BitVec.add_assoc _ _ _]
    exact (other 52 44 _ (by decide) (by decide)).trans (last _ _ 44)
  · rw [show o + 28 + word (8 * 3) = o + word 52 from BitVec.add_assoc _ _ _]
    exact last _ _ 52

end BtcLean.Impl.ISA.Taproot
