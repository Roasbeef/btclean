import BtcLean.Consensus.Pow.Work
import Mathlib.Data.Nat.Size
/-!
  # Block-proof equivalent time

  Bitcoin Core v28.0's `GetBlockProofEquivalentTime` (`src/chain.cpp:146-160`)
  converts a difference of cumulative work into seconds: how long the chain
  at the tip's difficulty would take to produce that much work. It takes the
  absolute difference of two entries' `nChainWork`, multiplies it by
  `nPowTargetSpacing` in 256-bit arithmetic, divides by `GetBlockProof` of
  the tip, and returns the quotient with the sign of the difference,
  saturated at `INT64_MAX` when the quotient needs more than 63 bits.

  `PowParams.blockProofEquivalentTime` transcribes it over the two
  `nChainWork` values and the tip's `nBits`. Three details are kept. The
  product is reduced modulo `2 ^ 256`, as `base_uint::operator*=` reduces
  it. The width test is `bits() > 63`, and `bits()` is `Nat.size`. Division
  by a zero block proof throws `uint_error` in Core
  (`src/arith_uint256.cpp:83-84`); the model returns `none` there.

  Core calls it in two places: `ConnectBlock`'s `assumevalid` test, which
  skips script checks below an assumed-valid block buried under at least two
  weeks of equivalent work (`src/validation.cpp:2483`), and
  `BlockRequestAllowed`'s stale-block test in net processing
  (`src/net_processing.cpp:2034`). Neither changes which chain or block is
  valid. It is transcribed to run Core's `GetBlockProofEquivalentTime_test`
  (`Tests/Pow.lean`).

  Checked claims:

  * `PowParams.blockProofEquivalentTime_of_mul`: on a chain whose blocks all
    carry the same bits with positive work `w`, the equivalent time between
    the entries with work `a * w` and `c * w` is `(a - c) * spacing`, when
    the product does not wrap and the result fits in 63 bits. This is the
    identity Core's test checks.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

namespace PowParams

/-- `GetBlockProofEquivalentTime`: the work between entries with cumulative
work `toWork` and `fromWork`, times the target spacing modulo `2 ^ 256`,
divided by the work of `tipBits`, signed as `toWork - fromWork` and saturated
at `2 ^ 63 - 1`; `none` when the tip's work is zero, where Core throws. -/
def blockProofEquivalentTime (p : PowParams) (toWork fromWork : Nat) (tipBits : UInt32) :
    Option Int :=
  let r := if fromWork < toWork then toWork - fromWork else fromWork - toWork
  let sign : Int := if fromWork < toWork then 1 else -1
  if blockProof tipBits = 0 then none
  else
    let quotient := r * p.targetSpacing % 2 ^ 256 / blockProof tipBits
    if 63 < Nat.size quotient then some (sign * (2 ^ 63 - 1)) else some (sign * quotient)

/-- If the tip's bits have positive work `w`, the distance `d` between `a`
and `c` satisfies `d * w * spacing < 2 ^ 256` and `d * spacing < 2 ^ 63`,
then the equivalent time from the entry with work `c * w` to the entry with
work `a * w` is `(a - c) * spacing` seconds. -/
theorem blockProofEquivalentTime_of_mul (p : PowParams) {tipBits : UInt32} {a c : Nat}
    (hw : 0 < blockProof tipBits)
    (hwrap : (a - c + (c - a)) * blockProof tipBits * p.targetSpacing < 2 ^ 256)
    (hfit : (a - c + (c - a)) * p.targetSpacing < 2 ^ 63) :
    p.blockProofEquivalentTime (a * blockProof tipBits) (c * blockProof tipBits) tipBits =
      some (((a : Int) - c) * p.targetSpacing) := by
  unfold blockProofEquivalentTime
  generalize blockProof tipBits = w at hw hwrap hfit ⊢
  have hquot (d : Nat) (hd : d * w * p.targetSpacing < 2 ^ 256) :
      d * w * p.targetSpacing % 2 ^ 256 / w = d * p.targetSpacing := by
    rw [Nat.mod_eq_of_lt hd, Nat.mul_right_comm, Nat.mul_div_cancel _ hw]
  have hsize (d : Nat) (hd : d * p.targetSpacing < 2 ^ 63) :
      ¬ 63 < Nat.size (d * p.targetSpacing) :=
    not_lt.mpr (Nat.size_le.mpr hd)
  dsimp only
  simp only [show w ≠ 0 by omega, ↓reduceIte]
  by_cases hlt : c * w < a * w
  · have hca : c < a := Nat.lt_of_mul_lt_mul_right hlt
    have hd : a - c + (c - a) = a - c := by omega
    rw [hd] at hwrap hfit
    simp only [hlt, ↓reduceIte, ← Nat.sub_mul, hquot _ hwrap, hsize _ hfit]
    push_cast [Nat.cast_sub hca.le]
    congr 1
    ring
  · have hac : a ≤ c := by
      by_contra h
      exact hlt (Nat.mul_lt_mul_of_pos_right (by omega) hw)
    have hd : a - c + (c - a) = c - a := by omega
    rw [hd] at hwrap hfit
    simp only [hlt, ↓reduceIte, ← Nat.sub_mul, hquot _ hwrap, hsize _ hfit]
    push_cast [Nat.cast_sub hac]
    congr 1
    ring

end PowParams

end BtcLean.Consensus
