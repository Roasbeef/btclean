import BtcLean
/-!
  # The block subsidy

  Transcribes the two subsidy tests of Bitcoin Core v28.0's
  `src/test/validation_tests.cpp` as `#guard`s:

  * `block_subsidy_test` (lines 24-54): for the mainnet interval 210,000 and
    for the intervals 150 and 1,000, the subsidy at the start of each of the
    first 64 halving periods is at most `50 * COIN` and half the previous one
    (starting from `100 * COIN` before height 0), and the subsidy at
    `64 * interval` is zero.
  * `subsidy_limit_test` (lines 56-67): summing the mainnet subsidy of every
    1,000th height below 14,000,000, times 1,000, each subsidy is at most
    `50 * COIN`, every partial sum is in `MoneyRange`, and the total is
    2,099,999,997,690,000.

  It also checks the mainnet subsidy on both sides of the first four halving
  heights and of 6,930,000, where it reaches zero.
-/

namespace Tests.BlockSubsidy

open BtcLean.Consensus

set_option linter.hashCommand false

/-- `TestBlockSubsidyHalvings` (`validation_tests.cpp:24-39`) for one
interval. -/
def subsidyHalvingsCheck (interval : Nat) : Bool :=
  let step := fun (acc : Bool × Nat) (halvings : Nat) =>
    let subsidy := blockSubsidy interval (halvings * interval)
    (acc.1 && subsidy ≤ 50 * coin && subsidy == acc.2 / 2, subsidy)
  ((List.range 64).foldl step (true, 50 * coin * 2)).1
    && blockSubsidy interval (64 * interval) == 0

-- `block_subsidy_test` (`validation_tests.cpp:48-54`).
#guard subsidyHalvingsCheck ChainParams.mainnet.subsidyHalvingInterval
#guard subsidyHalvingsCheck 150
#guard subsidyHalvingsCheck 1000

/-- `subsidy_limit_test` (`validation_tests.cpp:56-67`): every sampled
subsidy is at most `50 * COIN`, every partial sum is at most `MAX_MONEY`,
and the result is the final sum. -/
def subsidyLimitSum : Option Nat :=
  (List.range 14000).foldlM (init := 0) fun sum k =>
    let subsidy := blockSubsidy ChainParams.mainnet.subsidyHalvingInterval (k * 1000)
    let sum' := sum + subsidy * 1000
    if subsidy ≤ 50 * coin && sum' ≤ maxMoney then some sum' else none

#guard subsidyLimitSum == some 2099999997690000

-- The mainnet subsidy around the halvings and where it reaches zero.
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 0 == 5_000_000_000
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 209999 == 5_000_000_000
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 210000 == 2_500_000_000
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 420000 == 1_250_000_000
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 630000 == 625_000_000
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 840000 == 312_500_000
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 6929999 == 1
#guard blockSubsidy ChainParams.mainnet.subsidyHalvingInterval 6930000 == 0

end Tests.BlockSubsidy
