import BtcLean.Impl.ISA.Core.CheckerFields
import BtcLean.Impl.ISA.RV64.EngineWitnessSegment

/-!
  # Word fields for the Core transaction checker

  The checker, transaction header and records place four-byte
  values next to eight-byte pointers. A field uses only the
  specified byte count, including when a pointer follows it.

  Checked claims:
  * Four installed bytes recover the zero-extended low word.
  * Eight installed bytes recover the entire register.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The low bytes of a word occupy the indicated little-endian field. -/
def Field (m : Memory) (p : Word) (n : Nat) (v : Word) : Prop :=
  ∀ j, j < n → m (p + word j) = (v >>> (8 * j)).truncate 8

variable {m : Memory} {p v : Word} {n : Nat}

private theorem Field.same (h : Field m p n v) : storeLE n m p v = m := by
  funext x
  unfold storeLE
  dsimp only
  split
  · rename_i fit
    have value := h _ fit
    rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel] at value
    exact value.symm
  · rfl

/-- Reading all eight installed bytes yields the original word. -/
theorem Field.read8 (h : Field m p 8 v) : readLE m p 8 = v :=
  h.same ▸ readLE_store64 m p v

/-- A four-byte read recovers exactly the low 32 bits. -/
theorem Field.read4 (h : Field m p 4 v) :
    readLE m p 4 = (v.truncate 32).zeroExtend 64 := by
  have low : (readLE m p 4).truncate 32 = v.truncate 32 := h.same ▸ readLE_store32 m p v
  rw [← low]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases small : i < 32
  · simp [small, hi]
  simp only [readLE]
  interval_cases i <;> simp

/-- Any value below two to the 32nd power fits in a four-byte field. -/
theorem Field.readNat (h : Field m p 4 (word n)) (small : n < 2 ^ 32) :
    readLE m p 4 = word n := by
  rw [h.read4]
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.truncate,
    BitVec.zeroExtend]
  omega

/-- The four-byte segment packs a single integer without padding. -/
def field32 (p v : Word) : Segment :=
  ⟨p, 4, fun i => (v >>> (8 * i)).truncate 8⟩

end BtcLean.Impl.ISA.Core.Legacy
