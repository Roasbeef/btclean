import BtcLean.Impl.Btcd.RiscV.Heap
import BtcLean.Impl.Btcd.Refinement

/-!
  # Bitcoin Core's transaction fields for absolute finality

  Both Linux targets store the input vector at the start of CTransaction.
  Each CTxIn occupies 104 bytes and holds nSequence at offset 72.
  The element count fixes the end pointer without modular wraparound.

  Checked claims:
  * The cursor reaches the end exactly when the remaining list is empty.
  * Every sequence and header read survives writes to a disjoint frame.
-/

namespace BtcLean.Impl.ISA.Core

open BtcLean.Impl.Btcd.RiscV

/-- The remaining vector spans exactly the listed inputs. The sequence
of each element occupies four bytes at offset 72. -/
def Inputs (m : Memory) (p stop : Word) (xs : List (BitVec 32)) : Prop :=
  stop.toNat = p.toNat + xs.length * 104 ∧
  ∀ i, ∀ hi : i < xs.length,
    readLE m (p + BitVec.ofNat 64 (i * 104 + 72)) 4 = xs[i].zeroExtend 64

variable {m out : Memory} {p stop frame tx : Word} {size : Nat}
  {xs : List (BitVec 32)} {x lock : BitVec 32}

/-- An empty suffix has reached the end pointer. -/
theorem Inputs.empty (h : Inputs m p stop []) : stop = p :=
  BitVec.eq_of_toNat_eq (by simpa using h.1)

/-- A live cursor differs from the end pointer. The sequence read is
the head, and advancing by one element represents the tail. -/
theorem Inputs.next (h : Inputs m p stop (x :: xs)) :
    stop ≠ p ∧ readLE m (p + 72) 4 = x.zeroExtend 64 ∧ Inputs m (p + 104) stop xs := by
  have len := h.1
  simp only [List.length_cons] at len
  refine ⟨by rintro rfl; omega, h.2 0 (by simp), ?_, ?_⟩
  · have bound := stop.isLt
    rw [BitVec.toNat_add, show (104 : Word).toNat = 104 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i hi
    have field := h.2 (i + 1) (by simpa using hi)
    rw [BitVec.add_assoc, show (104 : Word) = BitVec.ofNat 64 104 from rfl,
      ← BitVec.ofNat_add, show 104 + (i * 104 + 72) = (i + 1) * 104 + 72 by omega]
    exact field

/-- Header and input fields read by IsFinalTx, with a separate stack
area that can hold the saved registers and stack guard. -/
structure Heap (m : Memory) (frame : Word) (size : Nat) (tx : Word)
    (lock : BitVec 32) (xs : List (BitVec 32)) : Prop where
  /-- The transaction header is outside the frame. -/
  header : DisjointRead frame size tx 56
  /-- The input vector is outside the frame. -/
  vector : DisjointRead frame size (readLE m tx 8) (xs.length * 104)
  /-- nLockTime follows the four-byte version field. -/
  lockTime : readLE m (tx + 52) 4 = lock.zeroExtend 64
  /-- The first two vector words delimit the inputs in transaction order. -/
  inputs : Inputs m (readLE m tx 8) (readLE m (tx + 8) 8) xs

/-- A change confined to the stack leaves every represented read intact. -/
theorem Heap.after (h : Heap m frame size tx lock xs)
    (same : ∀ a n, DisjointRead frame size a n → readLE out a n = readLE m a n) :
    readLE out (tx + 52) 4 = lock.zeroExtend 64 ∧
    Inputs out (readLE out tx 8) (readLE out (tx + 8) 8) xs := by
  have first : DisjointRead frame size tx 8 := fun i hi => h.header i (by omega)
  erw [same _ _ (h.header.field 52 4 (by decide)), same _ _ first,
    same _ _ (h.header.field 8 8 (by decide))]
  refine ⟨h.lockTime, h.inputs.1, ?_⟩
  intro i hi
  rw [same _ _ (h.vector.field (i * 104 + 72) 4 (by omega))]
  exact h.inputs.2 i hi

/-- Widening the unsigned nLockTime preserves its natural value. -/
theorem widen (lock : BitVec 32) :
    BitVec.ofInt 64 (lock.toNat : Int) = lock.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by decide)]
  exact Nat.mod_eq_of_lt (by have := lock.isLt; omega)

end BtcLean.Impl.ISA.Core
