import BtcLean.Impl.ISA.RV64.Chain.ByteVector
import BtcLean.Impl.ISA.RV64.Chain.MoveLibrary

/-!
# A comparison that finds no difference

Checked claims:

* `order_zero`: `memcmp` returns zero exactly if the bytes are the same.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {m : Memory} {a b v : Word} {n : Nat} {xs ys : List UInt8}

/-- `memcmp` returns zero exactly if the bytes are the same. -/
theorem order_zero (order : Order m a b n v) (one : Spells a xs m) (two : Spells b ys m)
    (left : xs.length = n) (right : ys.length = n) : v = 0#64 ↔ xs = ys := by
  obtain ⟨x, rfl, equal, first⟩ := order
  constructor
  · intro zero
    by_contra other
    classical
    have some : ∃ i, i < n ∧ m (a + word i) ≠ m (b + word i) := by
      by_contra none
      refine other (List.ext_getElem (left.trans right.symm) fun i lt lt' => ?_)
      have : m (a + word i) = m (b + word i) :=
        by_contra fun ne => none ⟨i, by omega, ne⟩
      rw [one i lt, two i lt'] at this
      exact UInt8.toBitVec_inj.mp this
    obtain ⟨lt, ne⟩ := Nat.find_spec some
    refine (first _ lt (fun j less => ?_) ne).1 ?_
    · exact by_contra fun other => Nat.find_min some less ⟨by omega, other⟩
    · clear equal first one two
      bv_decide
  · rintro rfl
    rw [equal fun i lt => (one i (by omega)).trans (two i (by omega)).symm]
    rfl

end BtcLean.Impl.ISA.RV64.Chain
