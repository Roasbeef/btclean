import BtcLean.Consensus.InputMoneyRange
import BtcLean.Consensus.PreBip34CoinbaseRepeats
import BtcLean.Consensus.Networks.Testnet3
import BtcLean.Consensus.Networks.Testnet4
import BtcLean.Consensus.Networks.Signet
import BtcLean.Consensus.Networks.Regtest
/-!
  # Valid chains on testnet3, testnet4, signet and regtest

  The freshness theorems of `Consensus/ChainFreshOutpoints.lean` and the
  supply and `MoneyRange` theorems of `Consensus/ValidChain.lean` and
  `Consensus/InputMoneyRange.lean` are stated for any `ChainParams` under
  side conditions on the parameters. This module checks those side
  conditions on the four other networks and states the results for each.

  ## Freshness

  The general freshness theorems need `NoTxidCollision`,
  `PreBip34CoinbaseRepeatsUnspent`, and `bip34ImpliesBip30Limit ≤ 2 ^ 31`.
  Every network has mainnet's limit, 1,983,702. On testnet4, signet and
  regtest the BIP34 height is 1, so `PreBip34CoinbaseRepeatsUnspent` has no
  case (`preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one`) and the
  results need only `NoTxidCollision`. On testnet3 the BIP34 height is
  21,111, and `coreFresh_testnet3` and `fresh_testnet3` keep both
  hypotheses, as on mainnet.

  ## Testnet3 coinbases below the BIP34 height

  `Consensus/PreBip34CoinbaseRepeats.lean` derives
  `PreBip34CoinbaseRepeatsUnspent` from four data facts over a list of
  repeat pairs and a list of indications. On testnet3 both lists are empty
  (`testnet3PreBip34Repeats`, `testnet3PreBip34Indications`), so the two
  facts about the listed pairs, `RepeatPairsUnspent` and
  `IndicatedCoinbasesDiffer`, hold with nothing to check, and
  `ValidChain.preBip34CoinbaseRepeatsUnspent_testnet3` needs only the other
  two: `PreBip34RepeatPairs` with no pairs (no two coinbases at heights 1
  to 21,110 have the same txid) and `PreBip34Indications` with no pairs (no
  coinbase there begins with the push of a height in [21,111, 1,983,702)).
  Both are statements about txids and scriptSigs only; neither mentions the
  coin set, as `PreBip34CoinbaseRepeatsUnspent` does.

  The two remain hypotheses (issue #41). `scripts/testnet3_pre_bip34_coinbases.py`
  checked them on Bitcoin Core's testnet3 block files written in April 2018,
  read directly. It selects the chain by Core v28.0's testnet3 `BIP34Hash`
  (`testnet3Bip34Hash`, the hash of block 21,111): from that block it walks
  back by previous-block hash to Core's asserted genesis hash, 21,112 blocks,
  checking each header's double SHA-256, each previous-hash link, and each
  block's merkle root against its txids. Among the 21,110 coinbases it found
  21,110 distinct txids and no indication. The run is evidence about one
  chain, not a proof: the Lean statements are over any list of blocks, and
  no test in the tree reads testnet3 blocks.

  The mainnet forms use no other fact about mainnet: neither the BIP34 hash
  nor the BIP30 exception blocks enter the proofs.

  ## Supply and `MoneyRange`

  `ChainParams.SubsidyBelowMaxMoney` holds exactly for the halving intervals
  from 1 to 210,000. Testnet3, testnet4 and signet have mainnet's interval,
  210,000, and so mainnet's bound, 2,099,999,997,690,000 satoshis. Regtest's
  interval is 150, and the coin set after any valid regtest chain holds at
  most 150 times 9,999,999,989, that is 1,499,999,998,350 satoshis. On all
  four, the input-value, fee and accumulated-fee `MoneyRange` checks are
  implied by the other premises, by `ValidChain.inputsValid_iff`,
  `ValidChain.blockInputsValidCore_iff` and
  `ValidChain.feesRule_holds_of_inputs` with the theorems below.

  Checked claims:

  * `ChainParams.testnet3_bip34ImpliesBip30Limit_le` and the three like it:
    each network's `bip34ImpliesBip30Limit` is at most `2 ^ 31`.
  * `ValidChain.coreFresh_testnet4`, `ValidChain.createsNoUnspent_testnet4`,
    `ValidChain.fresh_testnet4`, and the same for signet and regtest: the
    freshness results on these networks under `NoTxidCollision` alone.
  * `ValidChain.coreFresh_testnet3`, `ValidChain.fresh_testnet3`: the
    freshness results on testnet3 under `NoTxidCollision` and
    `PreBip34CoinbaseRepeatsUnspent`.
  * `ValidChain.preBip34CoinbaseRepeatsUnspent_testnet3`: on a valid
    testnet3 chain without collisions, `PreBip34RepeatPairs` and
    `PreBip34Indications` with empty lists give
    `PreBip34CoinbaseRepeatsUnspent`.
  * `ValidChain.coreFresh_testnet3_of_preBip34Data`,
    `ValidChain.fresh_testnet3_of_preBip34Data`: the testnet3 freshness
    results with those two data facts in place of
    `PreBip34CoinbaseRepeatsUnspent`.
  * `ChainParams.testnet3_subsidyBelowMaxMoney`,
    `ChainParams.testnet4_subsidyBelowMaxMoney`,
    `ChainParams.signet_subsidyBelowMaxMoney`,
    `ChainParams.regtest_subsidyBelowMaxMoney`: each network's subsidy
    schedule pays less than `maxMoney`.
  * `ValidChain.totalValue_regtest_le`: the coin set after any valid regtest
    chain holds at most 1,499,999,998,350 satoshis.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-! ## The limit -/

/-- On testnet3, the limit `bip34ImpliesBip30Limit` is at most `2 ^ 31`. -/
theorem ChainParams.testnet3_bip34ImpliesBip30Limit_le :
    ChainParams.testnet3.bip34ImpliesBip30Limit ≤ 2 ^ 31 :=
  ChainParams.mainnet_bip34ImpliesBip30Limit_le

/-- On testnet4, the limit `bip34ImpliesBip30Limit` is at most `2 ^ 31`. -/
theorem ChainParams.testnet4_bip34ImpliesBip30Limit_le :
    ChainParams.testnet4.bip34ImpliesBip30Limit ≤ 2 ^ 31 :=
  ChainParams.mainnet_bip34ImpliesBip30Limit_le

/-- On signet, the limit `bip34ImpliesBip30Limit` is at most `2 ^ 31`. -/
theorem ChainParams.signet_bip34ImpliesBip30Limit_le :
    ChainParams.signet.bip34ImpliesBip30Limit ≤ 2 ^ 31 :=
  ChainParams.mainnet_bip34ImpliesBip30Limit_le

/-- On regtest, the limit `bip34ImpliesBip30Limit` is at most `2 ^ 31`. -/
theorem ChainParams.regtest_bip34ImpliesBip30Limit_le :
    ChainParams.regtest.bip34ImpliesBip30Limit ≤ 2 ^ 31 :=
  ChainParams.mainnet_bip34ImpliesBip30Limit_le

/-! ## Freshness -/

section Fresh

variable {pow : PowParams} {genesis : Block} {blocks : List Block}

/-- On a valid testnet4 chain without collisions, no transaction after the
first of any block creates an outpoint that Core's running set holds after
the transaction's spends. -/
theorem ValidChain.coreFresh_testnet4 (h : ValidChain pow ChainParams.testnet4 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.testnet4).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.testnet4).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh_of_bip34Height_le_one hcollision ChainParams.testnet4_bip34ImpliesBip30Limit_le
    (by decide) hn

/-- On a valid testnet4 chain without collisions, a block whose coinbase does
not have the txid of an earlier block's coinbase has no output keyed by an
outpoint of the coin set before it. -/
theorem ValidChain.createsNoUnspent_testnet4
    (h : ValidChain pow ChainParams.testnet4 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    CreatesNoUnspent ((ChainState.genesis ChainParams.testnet4).successors (blocks.take n)).utxos
      blocks[n].txs.val :=
  h.createsNoUnspent_of_bip34Height_le_one hcollision
    ChainParams.testnet4_bip34ImpliesBip30Limit_le (by decide) hn hfirst

/-- On a valid testnet4 chain without collisions, a block whose coinbase does
not have the txid of an earlier block's coinbase creates no outpoint that the
tree's running set holds after the creating transaction's spends. -/
theorem ValidChain.fresh_testnet4 (h : ValidChain pow ChainParams.testnet4 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.testnet4).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.testnet4).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh_of_bip34Height_le_one hcollision ChainParams.testnet4_bip34ImpliesBip30Limit_le
    (by decide) hn hfirst

/-- On a valid signet chain without collisions, no transaction after the
first of any block creates an outpoint that Core's running set holds after
the transaction's spends. -/
theorem ValidChain.coreFresh_signet (h : ValidChain pow ChainParams.signet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.signet).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.signet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh_of_bip34Height_le_one hcollision ChainParams.signet_bip34ImpliesBip30Limit_le
    (by decide) hn

/-- On a valid signet chain without collisions, a block whose coinbase does
not have the txid of an earlier block's coinbase has no output keyed by an
outpoint of the coin set before it. -/
theorem ValidChain.createsNoUnspent_signet
    (h : ValidChain pow ChainParams.signet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    CreatesNoUnspent ((ChainState.genesis ChainParams.signet).successors (blocks.take n)).utxos
      blocks[n].txs.val :=
  h.createsNoUnspent_of_bip34Height_le_one hcollision
    ChainParams.signet_bip34ImpliesBip30Limit_le (by decide) hn hfirst

/-- On a valid signet chain without collisions, a block whose coinbase does
not have the txid of an earlier block's coinbase creates no outpoint that the
tree's running set holds after the creating transaction's spends. -/
theorem ValidChain.fresh_signet (h : ValidChain pow ChainParams.signet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.signet).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.signet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh_of_bip34Height_le_one hcollision ChainParams.signet_bip34ImpliesBip30Limit_le
    (by decide) hn hfirst

/-- On a valid regtest chain without collisions, no transaction after the
first of any block creates an outpoint that Core's running set holds after
the transaction's spends. -/
theorem ValidChain.coreFresh_regtest (h : ValidChain pow ChainParams.regtest (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.regtest).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.regtest).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh_of_bip34Height_le_one hcollision ChainParams.regtest_bip34ImpliesBip30Limit_le
    (by decide) hn

/-- On a valid regtest chain without collisions, a block whose coinbase does
not have the txid of an earlier block's coinbase has no output keyed by an
outpoint of the coin set before it. -/
theorem ValidChain.createsNoUnspent_regtest
    (h : ValidChain pow ChainParams.regtest (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    CreatesNoUnspent ((ChainState.genesis ChainParams.regtest).successors (blocks.take n)).utxos
      blocks[n].txs.val :=
  h.createsNoUnspent_of_bip34Height_le_one hcollision
    ChainParams.regtest_bip34ImpliesBip30Limit_le (by decide) hn hfirst

/-- On a valid regtest chain without collisions, a block whose coinbase does
not have the txid of an earlier block's coinbase creates no outpoint that the
tree's running set holds after the creating transaction's spends. -/
theorem ValidChain.fresh_regtest (h : ValidChain pow ChainParams.regtest (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.regtest).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.regtest).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh_of_bip34Height_le_one hcollision ChainParams.regtest_bip34ImpliesBip30Limit_le
    (by decide) hn hfirst

/-- On a valid testnet3 chain without collisions, under
`PreBip34CoinbaseRepeatsUnspent`, no transaction after the first of any
block creates an outpoint that Core's running set holds after the
transaction's spends. -/
theorem ValidChain.coreFresh_testnet3 (h : ValidChain pow ChainParams.testnet3 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34CoinbaseRepeatsUnspent ChainParams.testnet3 blocks) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.testnet3).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.testnet3).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh hcollision ChainParams.testnet3_bip34ImpliesBip30Limit_le hrepeats hn

/-- On a valid testnet3 chain without collisions, under
`PreBip34CoinbaseRepeatsUnspent`, a block whose coinbase does not have the
txid of an earlier block's coinbase creates no outpoint that the tree's
running set holds after the creating transaction's spends. -/
theorem ValidChain.fresh_testnet3 (h : ValidChain pow ChainParams.testnet3 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34CoinbaseRepeatsUnspent ChainParams.testnet3 blocks) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.testnet3).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.testnet3).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh hcollision ChainParams.testnet3_bip34ImpliesBip30Limit_le hrepeats hn hfirst

/-- The testnet3 blocks below the BIP34 height whose coinbase repeats an
earlier one, as (earlier height, repeating height): none.
`scripts/testnet3_pre_bip34_coinbases.py` found no two equal coinbase txids
among heights 1 to 21,110 of the chain ending at Core's testnet3 `BIP34Hash`,
read from local block files; the tree does not check it. -/
def testnet3PreBip34Repeats : List (Nat × Nat) := []

/-- The testnet3 blocks below the BIP34 height whose coinbase indicates a
height from the BIP34 height up to 1,983,702, as (block height, indicated
height): none. `scripts/testnet3_pre_bip34_coinbases.py` found no coinbase
among heights 1 to 21,110 of the chain ending at Core's testnet3 `BIP34Hash`
whose scriptSig begins with the push of such a height, read from local block
files; the tree does not check it. -/
def testnet3PreBip34Indications : List (Nat × Nat) := []

/-- On a valid testnet3 chain without collisions, if no two coinbases below
the BIP34 height have the same txid and no coinbase below it begins with the
push of a height from the BIP34 height up to the limit, then
`PreBip34CoinbaseRepeatsUnspent` holds. -/
theorem ValidChain.preBip34CoinbaseRepeatsUnspent_testnet3
    (h : ValidChain pow ChainParams.testnet3 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.testnet3 blocks testnet3PreBip34Repeats)
    (hindications :
      PreBip34Indications ChainParams.testnet3 blocks testnet3PreBip34Indications) :
    PreBip34CoinbaseRepeatsUnspent ChainParams.testnet3 blocks :=
  h.preBip34CoinbaseRepeatsUnspent hcollision hrepeats
    (fun _ _ hmem => by simp [testnet3PreBip34Repeats] at hmem) hindications
    (fun _ _ hmem => by simp [testnet3PreBip34Indications] at hmem)

/-- On a valid testnet3 chain without collisions, if no two coinbases below
the BIP34 height have the same txid and no coinbase below it begins with the
push of a height from the BIP34 height up to the limit, then no transaction
after the first of any block creates an outpoint that Core's running set
holds after the transaction's spends. -/
theorem ValidChain.coreFresh_testnet3_of_preBip34Data
    (h : ValidChain pow ChainParams.testnet3 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.testnet3 blocks testnet3PreBip34Repeats)
    (hindications :
      PreBip34Indications ChainParams.testnet3 blocks testnet3PreBip34Indications) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.testnet3).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.testnet3).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh_testnet3 hcollision
    (h.preBip34CoinbaseRepeatsUnspent_testnet3 hcollision hrepeats hindications) hn

/-- On a valid testnet3 chain without collisions, under the same two data
facts, a block whose coinbase does not have the txid of an earlier block's
coinbase creates no outpoint that the tree's running set holds after the
creating transaction's spends. -/
theorem ValidChain.fresh_testnet3_of_preBip34Data
    (h : ValidChain pow ChainParams.testnet3 (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.testnet3 blocks testnet3PreBip34Repeats)
    (hindications :
      PreBip34Indications ChainParams.testnet3 blocks testnet3PreBip34Indications) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.testnet3).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.testnet3).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh_testnet3 hcollision
    (h.preBip34CoinbaseRepeatsUnspent_testnet3 hcollision hrepeats hindications) hn hfirst

end Fresh

/-! ## Supply -/

/-- The testnet3 subsidy schedule pays less than `maxMoney`: its halving
interval is 210,000. -/
theorem ChainParams.testnet3_subsidyBelowMaxMoney : ChainParams.testnet3.SubsidyBelowMaxMoney :=
  (ChainParams.subsidyBelowMaxMoney_iff _).mpr (by decide)

/-- The testnet4 subsidy schedule pays less than `maxMoney`: its halving
interval is 210,000. -/
theorem ChainParams.testnet4_subsidyBelowMaxMoney : ChainParams.testnet4.SubsidyBelowMaxMoney :=
  (ChainParams.subsidyBelowMaxMoney_iff _).mpr (by decide)

/-- The signet subsidy schedule pays less than `maxMoney`: its halving
interval is 210,000. -/
theorem ChainParams.signet_subsidyBelowMaxMoney : ChainParams.signet.SubsidyBelowMaxMoney :=
  (ChainParams.subsidyBelowMaxMoney_iff _).mpr (by decide)

/-- The regtest subsidy schedule pays less than `maxMoney`: its halving
interval is 150. -/
theorem ChainParams.regtest_subsidyBelowMaxMoney : ChainParams.regtest.SubsidyBelowMaxMoney :=
  (ChainParams.subsidyBelowMaxMoney_iff _).mpr (by decide)

/-- The total value of the coin set after the blocks of any valid regtest
chain is at most 1,499,999,998,350 satoshis, 150 times 9,999,999,989. -/
theorem ValidChain.totalValue_regtest_le {pow : PowParams} {genesis : Block}
    {blocks : List Block} (h : ValidChain pow ChainParams.regtest (genesis :: blocks)) :
    ((ChainState.genesis ChainParams.regtest).successors blocks).utxos.totalValue
      ≤ 1_499_999_998_350 := by
  have hbound := (h.totalValue_lt_maxMoney ChainParams.regtest_subsidyBelowMaxMoney).1
  rw [periodSubsidySum_eq] at hbound
  exact hbound

end BtcLean.Consensus
