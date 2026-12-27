import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary
import BtcLean.Impl.ISA.RV64.Chain.Objects
import Mathlib.Data.List.Lex
import Mathlib.Data.Prod.Lex

/-!
  # The order of the outpoints in Core on RV64

  Core keeps the spent outputs of a transaction in a `std::set`. The set compares
  the hashes with `memcmp` and then the numbers of the outputs.

  Checked claims:
  * `order_less`: `memcmp` returns a negative number exactly if the first list of
    bytes is smaller.
  * `keyOf_less`: an outpoint is smaller exactly if its hash is smaller, or the
    hashes are equal and its number is smaller.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m : Memory} {a b v : Word} {n : Nat} {xs ys : List UInt8}

/-- The order of the set. The bytes and the number are natural numbers here. -/
def keyOf (x : OutPoint) : Lex (List Nat × Nat) :=
  toLex (x.txid.bytes.map UInt8.toNat, x.vout.toNat)

/-- Different outpoints have different keys. -/
theorem keyOf_injective : Function.Injective keyOf := fun x y same => by
  obtain ⟨⟨xs, _⟩, i⟩ := x
  obtain ⟨⟨ys, _⟩, j⟩ := y
  obtain ⟨one, two⟩ := Prod.ext_iff.mp (toLex.injective same)
  have bytes : xs = ys := List.map_injective_iff.mpr (fun _ _ => UInt8.toNat_inj.mp) one
  have number : i = j := UInt32.toNat_inj.mp two
  subst bytes number
  rfl

/-- The comparison of outpoints. -/
theorem keyOf_less {x y : OutPoint} : keyOf x < keyOf y ↔
    x.txid.bytes.map UInt8.toNat < y.txid.bytes.map UInt8.toNat ∨
      x.txid = y.txid ∧ x.vout.toNat < y.vout.toNat := by
  rw [keyOf, keyOf, Prod.Lex.toLex_lt_toLex]
  refine or_congr_right (and_congr_left fun _ => ⟨fun same => Subtype.ext ?_, fun same => ?_⟩)
  · exact List.map_injective_iff.mpr (fun _ _ => UInt8.toNat_inj.mp) same
  · rw [same]

/-- The sign of the result is the order of the bytes. -/
theorem order_less (order : Order m a b n v) (one : Spells a xs m) (two : Spells b ys m)
    (left : xs.length = n) (right : ys.length = n) :
    v.toInt < 0 ↔ xs.map UInt8.toNat < ys.map UInt8.toNat := by
  obtain ⟨x, rfl, same, sign⟩ := order
  rw [BitVec.toInt_signExtend_of_le (by decide)]
  subst left
  have at1 (i : Nat) (lt : i < xs.length) : (m (a + word i)).toNat = xs[i].toNat := by
    rw [one i lt]
    rfl
  have at2 (i : Nat) (lt : i < xs.length) :
      (m (b + word i)).toNat = (ys[i]'(right ▸ lt)).toNat := by
    rw [two i (right ▸ lt)]
    rfl
  have byte (i : Nat) (lt : i < xs.length) : m (a + word i) = m (b + word i) ↔
      xs[i].toNat = (ys[i]'(right ▸ lt)).toNat := by
    rw [← at1 i lt, ← at2 i lt, BitVec.toNat_inj]
  rw [List.lt_iff_exists]
  simp only [List.length_map, right, Nat.lt_irrefl, and_false, false_or, List.getElem_map]
  constructor
  · intro less
    have differ : ¬∀ i < xs.length, m (a + word i) = m (b + word i) := fun all => by
      rw [same all] at less
      exact absurd less (by decide)
    push Not at differ
    have first := Nat.find_spec differ
    have before {j : Nat} (lt : j < Nat.find differ) := Nat.find_min differ lt
    obtain ⟨lt, ne⟩ := first
    have eq (j : Nat) (less : j < Nat.find differ) : m (a + word j) = m (b + word j) :=
      not_not.mp fun no => before less ⟨less.trans lt, no⟩
    refine ⟨Nat.find differ, lt, lt, fun j less => (byte j (less.trans lt)).mp (eq j less),
      ?_⟩
    rw [← at1 _ lt, ← at2 _ lt]
    exact (sign _ lt eq ne).2.mp less
  · rintro ⟨i, lt, _, eq, less⟩
    refine (sign i lt (fun j before => (byte j (before.trans lt)).mpr (eq j before)) ?_).2.mpr ?_
    · rw [Ne, byte i lt]
      omega
    · rwa [at1 i lt, at2 i lt]

/-- The sign extension keeps the order of natural numbers. -/
theorem signed_less {a b : BitVec 32} :
    (a.signExtend 64).toNat < (b.signExtend 64).toNat ↔ a.toNat < b.toNat := by
  have one := a.isLt
  have two := b.isLt
  rw [BitVec.toNat_signExtend, BitVec.toNat_signExtend, BitVec.toNat_setWidth_of_le (by decide),
    BitVec.toNat_setWidth_of_le (by decide), BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  simp only [decide_eq_true_eq]
  split <;> split <;> omega

/-- And it keeps different numbers apart. -/
theorem signed_eq {a b : BitVec 32} : a.signExtend 64 = b.signExtend 64 ↔ a = b := by
  refine ⟨fun same => BitVec.eq_of_toNat_eq ?_, fun same => congrArg _ same⟩
  have one := (signed_less (a := a) (b := b)).not
  have two := (signed_less (a := b) (b := a)).not
  rw [same] at one two
  have one := one.mp (Nat.lt_irrefl _)
  have two := two.mp (Nat.lt_irrefl _)
  omega

/-- A number of an output that was read with a sign extension. -/
theorem vout_narrow (x : UInt32) : (x.toBitVec.setWidth 64).setWidth 32 = x.toBitVec := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

end BtcLean.Impl.ISA.RV64.Chain
