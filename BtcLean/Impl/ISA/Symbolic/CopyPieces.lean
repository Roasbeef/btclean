import BtcLean.Impl.ISA.Symbolic.Reads
import BtcLean.Impl.ISA.Symbolic.Copies

/-!
  # A copy in pieces

  A compiler replaces a short call of `memcpy` by loads and stores. The pieces
  may overlap, and their order is not the one of the addresses.

  Checked claims:
  * A store of a word of the source copies its bytes and keeps the copies.
  * If each byte lies in one of the pieces, the whole range is a copy.
-/

namespace BtcLean.Impl.ISA.Symbolic

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- Only the `k` bytes at `dst` changed. Those at the offsets in `S` are the
bytes at `src`. -/
structure Partly (m heap : Memory) (dst src : Word) (k : Nat) (S : Nat → Prop) : Prop where
  /-- The range that may differ. -/
  changes : Changes [(dst, k)] m heap
  /-- The bytes that are copied. -/
  same : ∀ i < k, S i → heap (dst + BitVec.ofNat 64 i) = m (src + BitVec.ofNat 64 i)

variable {m heap : Memory} {dst src a b v : Word} {k w j : Nat} {S T : Nat → Prop}

/-- No byte is copied at the start. -/
theorem Partly.start : Partly m m dst src k fun _ => False :=
  ⟨.refl, fun _ _ no => no.elim⟩

/-- A store of a word of the source. -/
theorem Partly.step (h : Partly m heap dst src k S) (ha : a = dst + BitVec.ofNat 64 j)
    (hb : b = src + BitVec.ofNat 64 j) (fit : j + w ≤ k) (small : k < 2 ^ 64) (most : w ≤ 8)
    (value : v.setWidth (8 * w) = (readLE m b w).setWidth (8 * w)) :
    Partly m (storeLE w heap a v) dst src k fun i => S i ∨ j ≤ i ∧ i < j + w := by
  subst ha hb
  refine ⟨h.changes.trans (Changes.store (.head _) fit rfl _ _), fun i lt covered => ?_⟩
  have place : (dst + BitVec.ofNat 64 i - (dst + BitVec.ofNat 64 j)).toNat =
      (BitVec.ofNat 64 i - BitVec.ofNat 64 j).toNat := by
    congr 1
    bv_omega
  change (if (dst + BitVec.ofNat 64 i - (dst + BitVec.ofNat 64 j)).toNat < w then _ else _) = _
  rw [place]
  by_cases inside : j ≤ i ∧ i < j + w
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le inside.1
    have at_ : (BitVec.ofNat 64 (j + d) - BitVec.ofNat 64 j).toNat = d := by bv_omega
    have less : d < w := by omega
    rw [at_, ite_eq_left less, BitVec.ofNat_add, ← BitVec.add_assoc]
    refine Eq.trans ?_ (readLE_byte m (src + BitVec.ofNat 64 j) most less)
    apply BitVec.eq_of_getLsbD_eq
    intro n lt
    have bit := congrArg (·.getLsbD (8 * d + n)) value
    simp only [BitVec.getLsbD_setWidth, decide_eq_true (show 8 * d + n < 8 * w by omega),
      Bool.true_and] at bit
    simpa only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      decide_eq_true lt, Bool.true_and] using bit
  · rw [ite_eq_right (by bv_omega)]
    exact h.same i lt (covered.resolve_right inside)

/-- Every byte lies in a piece. -/
theorem Partly.whole (h : Partly m heap dst src k S) (all : ∀ i < k, S i) :
    Copy m heap dst src k := fun i lt => h.same i lt (all i lt)

/-- The pieces can be written in another way. -/
theorem Partly.mono (h : Partly m heap dst src k S) (sub : ∀ i < k, T i → S i) :
    Partly m heap dst src k T := ⟨h.changes, fun i lt t => h.same i lt (sub i lt t)⟩

end BtcLean.Impl.ISA.Symbolic
