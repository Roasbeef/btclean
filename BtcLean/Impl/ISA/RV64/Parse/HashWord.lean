import BtcLean.Impl.ISA.BlockImages.CoreTxHashRV64
import BtcLean.Impl.ISA.RV64.Chain.Hasher

/-!
  # Stored numbers and their encodings on RV64

  Checked claims:
  * `spells_word`: a number of `k` bytes in memory is its encoding on the wire.
  * `spells_byte`: a stored byte is a list of one byte.
  * `signed_word`: a store of a sign-extended number stores the number.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Serialize
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open Chain

variable {m : Memory} {a : Word} {k : Nat}

/-- The byte `i` of a little-endian encoding. -/
theorem encode_byte : ∀ {k : Nat} (v : BitVec (8 * k)) (i : Nat)
    (lt : i < (encodeBitVecLE k v).length),
    (encodeBitVecLE k v)[i].toBitVec = (v >>> (8 * i)).setWidth 8
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | k + 1, v, 0, _ => by simp [encodeBitVecLE]
  | k + 1, v, i + 1, lt => by
    have low : 8 * (i + 1) + 8 ≤ 8 * (k + 1) := by
      rw [encodeBitVecLE_length] at lt
      omega
    simp only [encodeBitVecLE, List.getElem_cons_succ]
    rw [encode_byte]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and,
      show 8 * i + j < 8 * k by omega, show 8 + (8 * i + j) = 8 * (i + 1) + j by omega]

/-- A stored number is its encoding on the wire. -/
theorem spells_word (small : k ≤ 8) {v : BitVec (8 * k)} (h : readLE m a k = v.setWidth 64) :
    Spells a (encodeBitVecLE k v) m := fun i lt => by
  refine Eq.trans ?_ (encode_byte v i lt).symm
  rw [encodeBitVecLE_length] at lt
  rw [← readLE_byte m a small lt, h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj,
    show 8 * i + j < 64 by omega, decide_true, Bool.true_and]

/-- A stored byte. -/
theorem spells_byte {x : UInt8} (h : readLE m a 1 = x.toBitVec.setWidth 64) :
    Spells a [x] m := fun i lt => by
  obtain rfl : i = 0 := by simpa using lt
  have := congrArg (BitVec.setWidth 8) h
  simpa [readLE, Tokenizer.word] using this

/-- The four lower bytes of a sign-extended number. -/
theorem signed_word (x : BitVec 32) : ((BitVec.signExtend 64 x >>> 0).setWidth 32).setWidth 64 =
    x.setWidth 64 := by
  bv_decide

end BtcLean.Impl.ISA.RV64.Parse
