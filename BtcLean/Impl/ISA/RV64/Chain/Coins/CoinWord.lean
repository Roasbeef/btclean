import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinAt

/-!
# The word with the height of a coin

`Coin` keeps its height and its coinbase flag in one word of 32 bits. The compiled code
tests the lowest bit and shifts it out.

Checked claims:

* `code_flag`: the lowest bit is the coinbase flag.
* `code_height`: the other bits are the height.
* `depth_int`: the difference of two heights as a signed number.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic

variable {m : Memory} {x : Word} {origin : Provenance}

/-- The flag is the lowest bit. -/
private theorem flag_word (v f : Word) (bit : f ≤ 1#64) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (2#64 * v + f)) &&& 1#64 = f := by
  bv_decide

/-- The height is above it. -/
private theorem height_word (v f w : Word) (bit : f ≤ 1#64) (small : v < 2147483648#64)
    (same : w.setWidth 32 = (2#64 * v + f).setWidth 32) :
    w >>> 1 &&& 2147483647#64 = v := by
  bv_decide

/-- The parts of the word. -/
theorem code_word (origin : Provenance) : BitVec.ofNat 64 (coinCode origin) =
    2#64 * BitVec.ofNat 64 origin.height + if origin.coinbase then 1#64 else 0#64 := by
  rw [coinCode, BitVec.ofNat_add, BitVec.ofNat_mul]
  cases origin.coinbase <;> rfl

/-- The test for a coinbase. -/
theorem code_flag (origin : Provenance) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (coinCode origin))) &&& 1#64 =
      if origin.coinbase then 1#64 else 0#64 := by
  rw [code_word]
  exact flag_word _ _ (by cases origin.coinbase <;> decide)

/-- The low half of a word in memory. -/
theorem low_four (m : Memory) (a : Word) :
    (readLE m a 8).setWidth 32 = (readLE m a 4).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [BitVec.getLsbD_setWidth, readLE_bit m a (by decide : 8 ≤ 8),
    readLE_bit m a (by decide : 4 ≤ 8), lt, decide_true, Bool.true_and, show i < 8 * 8 by omega]

/-- The height in the word. -/
theorem code_height (at_ : readLE m x 4 = BitVec.ofNat 64 (coinCode origin))
    (small : origin.height < 2 ^ 31) :
    readLE m x 8 >>> 1 &&& 2147483647#64 = BitVec.ofNat 64 origin.height := by
  refine height_word _ (if origin.coinbase then 1#64 else 0#64) _
    (by cases origin.coinbase <;> decide) ?_ (by rw [low_four, at_, code_word])
  rw [BitVec.lt_def, toNat_small (by omega)]
  exact small

/-- A difference of heights as a signed number. -/
theorem depth_int {n k : Nat} (one : n < 2 ^ 31) (two : k < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n - BitVec.ofNat 64 k))).toInt =
      (n : Int) - k := by
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_setWidth, BitVec.toNat_sub,
    toNat_small (by omega), toNat_small (by omega), Int.bmod_def]
  omega

end BtcLean.Impl.ISA.RV64.Chain
