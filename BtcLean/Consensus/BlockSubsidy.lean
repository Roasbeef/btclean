import BtcLean.Consensus.ChainParams
import BtcLean.Consensus.Limits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-!
  # The block subsidy

  `blockSubsidy` transcribes Bitcoin Core v28.0's `GetBlockSubsidy`
  (`src/validation.cpp:1919-1930`): with `halvings = nHeight /
  nSubsidyHalvingInterval`, the subsidy is `50 * COIN` shifted right by
  `halvings`, and zero once `halvings` is at least 64, where the C++ shift
  would be undefined. Core's `nHeight` is an `int` and the result a `CAmount`
  (`int64_t`); here both are `Nat`, which agrees with Core on every
  non-negative height. A halving interval of zero is a division by zero in
  Core; here it gives zero halvings, and the theorems that need a positive
  interval assume one.

  The mainnet coinbase may claim at most this subsidy plus the block's fees
  (`bad-cb-amount`, `validation.cpp:2689-2693`). That rule is not stated
  here: it needs the fee sum of the block's transactions, which needs the
  coins they spend.

  Checked claims:
  * `blockSubsidy_of_lt`: below 64 halvings the subsidy is `50 * coin`
    divided by two to the number of halvings.
  * `blockSubsidy_antitone`: the subsidy never increases with height.
  * `blockSubsidy_le_initial`: the subsidy is at most `50 * coin`.
  * `blockSubsidy_eq_zero_of_le`: from height `64 * interval`, for a positive
    interval, the subsidy is zero.
  * `blockSubsidy_mainnet_eq_zero_iff`: on mainnet the subsidy is zero
    exactly from height 6,930,000 (33 halvings), because
    `50 * coin < 2 ^ 33`. The tests, not a theorem, show that the last
    positive subsidy, at height 6,929,999, is 1 satoshi.
  * `sum_blockSubsidy_mainnet`: the sum of the mainnet subsidies of heights
    `0` to `n - 1` is 2,099,999,997,690,000 satoshis for every
    `n ≥ 6,930,000`, so this is the total over all heights.
  * `sum_blockSubsidy_mainnet_lt_maxMoney`: that total is below `maxMoney`.
  * `periodSubsidySum_eq`: the subsidies at the start of the 64 halving
    periods sum to 9,999,999,989 satoshis.
  * `sum_blockSubsidy_le`: for a positive halving interval, the subsidies of
    any prefix of heights sum to at most the interval times that sum.
  * `ChainParams.subsidyBelowMaxMoney_iff`: the decidable predicate
    `ChainParams.SubsidyBelowMaxMoney` (a positive interval whose total
    subsidy is below `maxMoney`) holds exactly for the intervals 1 to
    210,000.
  * `sum_blockSubsidy_lt_maxMoney`, `ChainParams.mainnet_subsidyBelowMaxMoney`:
    under the predicate every prefix sum is below `maxMoney`, and mainnet
    satisfies it.
-/

namespace BtcLean.Consensus

/-- The number of satoshis in one bitcoin (`COIN`, `consensus/amount.h:15`). -/
def coin : Nat := 100_000_000

/-- The subsidy of the block at `height` under a halving interval
(`GetBlockSubsidy`, `validation.cpp:1919-1930`). -/
def blockSubsidy (halvingInterval height : Nat) : Nat :=
  let halvings := height / halvingInterval
  if 64 ≤ halvings then 0 else (50 * coin) >>> halvings

/-- The subsidy of the block at `height` is `50 * coin` divided by two to the
number of halvings, truncated, when there are fewer than 64 halvings. -/
theorem blockSubsidy_of_lt {halvingInterval height : Nat}
    (h : height / halvingInterval < 64) :
    blockSubsidy halvingInterval height = 50 * coin / 2 ^ (height / halvingInterval) := by
  simp only [blockSubsidy, Nat.shiftRight_eq_div_pow]
  rw [ite_eq_right (by omega)]

/-- The subsidy never increases with height. -/
theorem blockSubsidy_antitone (halvingInterval : Nat) :
    Antitone (blockSubsidy halvingInterval) := by
  intro a b hab
  have hd : a / halvingInterval ≤ b / halvingInterval := Nat.div_le_div_right hab
  by_cases hb : 64 ≤ b / halvingInterval
  · simp [blockSubsidy, hb]
  · rw [blockSubsidy_of_lt (by omega), blockSubsidy_of_lt (by omega)]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hd) (by positivity)

/-- The subsidy is at most `50 * coin`. -/
theorem blockSubsidy_le_initial (halvingInterval height : Nat) :
    blockSubsidy halvingInterval height ≤ 50 * coin := by
  unfold blockSubsidy
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _

/-- For a positive halving interval, the subsidy is zero from height
`64 * halvingInterval`. -/
theorem blockSubsidy_eq_zero_of_le {halvingInterval height : Nat} (hpos : 0 < halvingInterval)
    (h : 64 * halvingInterval ≤ height) : blockSubsidy halvingInterval height = 0 := by
  have : 64 ≤ height / halvingInterval := (Nat.le_div_iff_mul_le hpos).mpr (by linarith)
  simp [blockSubsidy, this]

/-- On mainnet the subsidy is zero exactly from height 6,930,000, the
start of the 33rd halving. -/
theorem blockSubsidy_mainnet_eq_zero_iff (height : Nat) :
    blockSubsidy ChainParams.mainnet.subsidyHalvingInterval height = 0 ↔ 6_930_000 ≤ height := by
  simp only [ChainParams.mainnet]
  by_cases h64 : 64 ≤ height / 210000
  · simp only [blockSubsidy, h64, ite_true, true_iff]; omega
  · rw [blockSubsidy_of_lt (by omega), Nat.div_eq_zero_iff_lt (by positivity)]
    constructor
    · intro hlt
      by_contra hh
      have hk : height / 210000 ≤ 32 := by omega
      have : 2 ^ (height / 210000) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hk
      simp only [coin] at hlt
      omega
    · intro hh
      have hk : 33 ≤ height / 210000 := by omega
      have : 2 ^ 33 ≤ 2 ^ (height / 210000) := Nat.pow_le_pow_right (by norm_num) hk
      simp only [coin]
      omega

/-- The subsidies of the `halvingInterval` blocks of halving period `k` sum
to `halvingInterval` times the subsidy at the start of that period. -/
private theorem sum_period (halvingInterval k : Nat) (hpos : 0 < halvingInterval) :
    ∑ i ∈ Finset.range halvingInterval, blockSubsidy halvingInterval (halvingInterval * k + i) =
      halvingInterval * blockSubsidy halvingInterval (halvingInterval * k) := by
  have hdiv (i : Nat) (hi : i < halvingInterval) :
      (halvingInterval * k + i) / halvingInterval = k := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hi, Nat.zero_add]
  have hk : halvingInterval * k / halvingInterval = k := by
    rw [Nat.mul_div_cancel_left _ hpos]
  rw [Finset.sum_congr rfl fun i hi =>
    show blockSubsidy halvingInterval (halvingInterval * k + i) =
        blockSubsidy halvingInterval (halvingInterval * k) by
      simp only [blockSubsidy, hdiv i (Finset.mem_range.mp hi), hk]]
  simp

/-- The subsidies of the first `n` halving periods sum to the interval times
the sum of each period's starting subsidy. -/
private theorem sum_periods (halvingInterval n : Nat) (hpos : 0 < halvingInterval) :
    ∑ h ∈ Finset.range (halvingInterval * n), blockSubsidy halvingInterval h =
      halvingInterval *
        ∑ k ∈ Finset.range n, blockSubsidy halvingInterval (halvingInterval * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, sum_period _ _ hpos, Finset.sum_range_succ,
      Nat.mul_add]

/-- For every `n` from 6,930,000 on, the mainnet subsidies of heights `0` to
`n - 1` sum to 2,099,999,997,690,000 satoshis. -/
theorem sum_blockSubsidy_mainnet {n : Nat} (hn : 6_930_000 ≤ n) :
    ∑ h ∈ Finset.range n, blockSubsidy ChainParams.mainnet.subsidyHalvingInterval h =
      2_099_999_997_690_000 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range m,
      blockSubsidy ChainParams.mainnet.subsidyHalvingInterval (6_930_000 + i) = 0 :=
    Finset.sum_eq_zero fun i _ => (blockSubsidy_mainnet_eq_zero_iff _).mpr (by omega)
  rw [hzero, Nat.add_zero, show (6_930_000 : Nat) = 210000 * 33 from rfl]
  simp only [ChainParams.mainnet]
  rw [sum_periods _ _ (by norm_num)]
  decide +kernel

/-- The total mainnet subsidy is below `maxMoney`, 21 million bitcoin. -/
theorem sum_blockSubsidy_mainnet_lt_maxMoney {n : Nat} (hn : 6_930_000 ≤ n) :
    ∑ h ∈ Finset.range n, blockSubsidy ChainParams.mainnet.subsidyHalvingInterval h <
      maxMoney := by
  rw [sum_blockSubsidy_mainnet hn, maxMoney]
  norm_num

/-! ## The total subsidy under any positive halving interval -/

/-- The sum of the subsidies at the start of the 64 halving periods,
`50 * coin` shifted right by `0` to `63`: the total subsidy is the halving
interval times this sum. -/
def periodSubsidySum : Nat :=
  ∑ k ∈ Finset.range 64, (50 * coin) >>> k

/-- The subsidies at the start of the 64 halving periods sum to
9,999,999,989 satoshis. -/
theorem periodSubsidySum_eq : periodSubsidySum = 9_999_999_989 := by
  decide +kernel

/-- For a positive halving interval, the subsidies of the heights below any
`n` sum to at most the interval times `periodSubsidySum`. -/
theorem sum_blockSubsidy_le {halvingInterval : Nat} (hpos : 0 < halvingInterval) (n : Nat) :
    ∑ h ∈ Finset.range n, blockSubsidy halvingInterval h
      ≤ halvingInterval * periodSubsidySum := by
  have hsub : ∑ h ∈ Finset.range n, blockSubsidy halvingInterval h
      ≤ ∑ h ∈ Finset.range (halvingInterval * 64 + n), blockSubsidy halvingInterval h :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hzero : ∑ i ∈ Finset.range n, blockSubsidy halvingInterval (halvingInterval * 64 + i)
      = 0 :=
    Finset.sum_eq_zero fun i _ => blockSubsidy_eq_zero_of_le hpos (by omega)
  have hstart : ∑ k ∈ Finset.range 64, blockSubsidy halvingInterval (halvingInterval * k)
      = periodSubsidySum := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk : k < 64 := Finset.mem_range.mp hk
    have hdiv : halvingInterval * k / halvingInterval = k := Nat.mul_div_cancel_left _ hpos
    simp only [blockSubsidy, hdiv]
    rw [ite_eq_right (by omega)]
  rw [Finset.sum_range_add, hzero, Nat.add_zero, sum_periods _ _ hpos, hstart] at hsub
  exact hsub

/-- The subsidy schedule of the parameters pays less than `maxMoney` over
all heights: the halving interval is positive, and the interval times
`periodSubsidySum` is below `maxMoney`. With interval zero Core divides by
zero and the subsidy here never halves, so the interval must be positive.
The condition holds exactly for the intervals from 1 to 210,000. -/
def ChainParams.SubsidyBelowMaxMoney (params : ChainParams) : Prop :=
  0 < params.subsidyHalvingInterval ∧
    params.subsidyHalvingInterval * periodSubsidySum < maxMoney

/-- Decides `ChainParams.SubsidyBelowMaxMoney` by comparing numbers. -/
instance instDecidableSubsidyBelowMaxMoney (params : ChainParams) :
    Decidable params.SubsidyBelowMaxMoney :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The subsidy schedule of the parameters pays less than `maxMoney` exactly
when the halving interval is from 1 to 210,000. -/
theorem ChainParams.subsidyBelowMaxMoney_iff (params : ChainParams) :
    params.SubsidyBelowMaxMoney ↔
      0 < params.subsidyHalvingInterval ∧ params.subsidyHalvingInterval ≤ 210000 := by
  unfold SubsidyBelowMaxMoney
  rw [periodSubsidySum_eq, maxMoney]
  omega

/-- Under parameters whose subsidy schedule pays less than `maxMoney`, the
subsidies of the heights below any `n` sum to at most the halving interval
times `periodSubsidySum`, which is below `maxMoney`. -/
theorem sum_blockSubsidy_lt_maxMoney {params : ChainParams}
    (hparams : params.SubsidyBelowMaxMoney) (n : Nat) :
    ∑ h ∈ Finset.range n, blockSubsidy params.subsidyHalvingInterval h
        ≤ params.subsidyHalvingInterval * periodSubsidySum ∧
      ∑ h ∈ Finset.range n, blockSubsidy params.subsidyHalvingInterval h < maxMoney :=
  ⟨sum_blockSubsidy_le hparams.1 n, (sum_blockSubsidy_le hparams.1 n).trans_lt hparams.2⟩

/-- The mainnet subsidy schedule pays less than `maxMoney`: the interval
210,000 times 9,999,999,989 is 2,099,999,997,690,000. -/
theorem ChainParams.mainnet_subsidyBelowMaxMoney : ChainParams.mainnet.SubsidyBelowMaxMoney := by
  refine ⟨by decide, ?_⟩
  rw [periodSubsidySum_eq, maxMoney]
  change 210000 * 9_999_999_989 < 21_000_000 * 100_000_000
  norm_num

end BtcLean.Consensus
