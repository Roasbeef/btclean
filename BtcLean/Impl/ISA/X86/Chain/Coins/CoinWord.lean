import BtcLean.Impl.ISA.RV64.Chain.Coins.CoinWord

/-!
# The word with the height of a coin on x86-64

`Coin` keeps its height and its coinbase flag in one word of 32 bits. The compiled code tests
the lowest bit of the first byte and shifts it out of the word.

Checked claims:

* `coin_flag`: the lowest bit is the coinbase flag.
* `coin_height`: the other bits are the height.
* `coin_depth`: the difference to the height of a block as a signed number.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (code_word coinCode)
open BtcLean.Impl.ISA.Symbolic

variable {m : Memory} {x : Word} {origin : Provenance}

/-- The lowest byte of a word in memory. -/
private theorem low_byte (m : Memory) (a : Word) :
    (readLE m a 1).setWidth 8 = (readLE m a 4).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [BitVec.getLsbD_setWidth, readLE_bit m a (by decide : 1 ≤ 8),
    readLE_bit m a (by decide : 4 ≤ 8), lt, decide_true, Bool.true_and,
    show i < 8 * 4 by omega]

/-- The flag is the lowest bit. -/
theorem coin_flag (at_ : readLE m x 4 = BitVec.ofNat 64 (coinCode origin)) :
    (readLE m x 1).setWidth 8 &&& 1#8 = if origin.coinbase then 1#8 else 0#8 := by
  rw [low_byte, at_]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show (1#8).toNat = 1 from rfl,
    Nat.and_one_is_mod, coinCode]
  cases origin.coinbase <;> simp only [Bool.toNat_false, Bool.toNat_true, ↓reduceIte,
    Bool.false_eq_true, BitVec.toNat_ofNat] <;> omega

/-- The height is above it. -/
theorem coin_height (small : origin.height < 2 ^ 31) :
    (BitVec.ofNat 64 (coinCode origin)).setWidth 32 >>> 1 = BitVec.ofNat 32 origin.height := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, coinCode]
  cases origin.coinbase <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

/-- The depth of the coin below a block as a signed number. -/
theorem coin_depth {n : Nat} (one : n < 2 ^ 31) (two : origin.height < 2 ^ 31) :
    ((BitVec.ofNat 64 n).setWidth 32 - (BitVec.ofNat 64 (coinCode origin)).setWidth 32 >>> 1).toInt
      = (n : Int) - origin.height := by
  rw [coin_height two, BitVec.toInt_eq_toNat_bmod, BitVec.toNat_sub, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Int.bmod_def]
  omega

end BtcLean.Impl.ISA.X86.Chain
