import BtcLean.Consensus.ChainFreshOutpoints
/-!
  # Repeats of pre-BIP34 coinbases, reduced to named data facts

  `Consensus/ChainFreshOutpoints.lean` proves its freshness results under
  `PreBip34CoinbaseRepeatsUnspent`: below `bip34ImpliesBip30Limit`, a block
  whose coinbase has the txid of a coinbase below the BIP34 height recreates,
  with a spendable output, only outpoints that are unspent before it. Core accepts chains that break
  it, so it cannot come from the rules alone. This module splits it into
  one theorem and four smaller statements about the chain's data, and
  derives the old hypothesis from them.

  ## The theorem

  From the BIP34 height the coinbase scriptSig of a block must begin with
  the push of the block's height (`coinbaseHeight`). Without a collision,
  equal txids mean equal bodies, so a coinbase at height `n` at or above the
  BIP34 height that has the txid of an earlier coinbase forces the earlier
  coinbase's scriptSig to begin with the push of `n`
  (`ValidChain.coinbaseHeightPrefix_prefix_of_repeat`). This is Core's
  argument at `validation.cpp:2512-2524`: a coinbase below the BIP34 height
  can be repeated at or above it only at the height it indicates.

  ## The data facts

  A repeat of a coinbase from block `m` (height `m + 1`, below the BIP34
  height) at block `n` (height `n + 1`, below the limit) falls in one of two
  cases.

  * Both below the BIP34 height. Coinbases there are unconstrained, so
    which of them repeat is a fact about the data:
    `PreBip34RepeatPairs params blocks repeats` says every such repeat is a
    listed pair of heights, and `RepeatPairsUnspent params blocks repeats`
    says that at each listed pair the repeating coinbase recreates only
    unspent outpoints where its output is spendable. On mainnet the list
    is `mainnetPreBip34Repeats`, the pairs 91,722/91,880 and
    91,812/91,842, and Core's comment at
    `validation.cpp:2507-2511` states that in each the duplicate overwrote
    the first coinbase before it was spent.
  * The later at or above the BIP34 height. By the theorem the earlier
    coinbase indicates height `n + 1`. `PreBip34Indications params blocks
    indications` says every coinbase below the BIP34 height that indicates a
    height from the BIP34 height up to the limit is a listed pair (block
    height, indicated height), and `IndicatedCoinbasesDiffer blocks
    indications` says that at each listed pair the block at the indicated
    height has a coinbase with a different txid. On mainnet the list is
    `mainnetPreBip34Indications`, the single pair 176,684/490,897 (Core's
    comment at `validation.cpp:2512-2557`).

  `ValidChain.preBip34CoinbaseRepeatsUnspent` derives
  `PreBip34CoinbaseRepeatsUnspent` from the four, with `NoTxidCollision`.
  `ValidChain.coreFresh_mainnet_of_preBip34Data` and
  `ValidChain.fresh_mainnet_of_preBip34Data` restate the mainnet freshness
  results under them.

  ## What is checked where

  `Tests/PreBip34Coinbases.lean` checks, on the real mainnet blocks, pinned
  by hash: the coinbases of 91,880 and 91,842 have the txids of those of
  91,722 and 91,812 (so the listed repeat pairs are repeats); the coinbase
  of 176,684 begins with the push of 490,897, and block 490,897's coinbase
  has a different txid (`IndicatedCoinbasesDiffer` at the one mainnet pair);
  and the coinbase of 209,920 begins with the push of 209,921 while block
  209,921's coinbase has a different txid, one instance of
  `PreBip34RepeatPairs` (209,921 is below the BIP34 height, so it would
  be a repeat wholly below it).

  What remains assumed on mainnet, each a statement over the chain's blocks
  that a scan could discharge:

  * `PreBip34RepeatPairs` with `mainnetPreBip34Repeats`: no two of the
    227,930 coinbases below the BIP34 height have the same txid except the
    two listed pairs. Checking it needs every coinbase txid below 227,931.
  * `PreBip34Indications` with `mainnetPreBip34Indications`: no coinbase
    below the BIP34 height other than 176,684's begins with the push of a
    height in [227,931, 1,983,702). Checking it needs every coinbase
    scriptSig below 227,931. Core's comment and the analysis on Bitcoin Core
    pull request 12204 report the exhaustive search that found it.
  * `RepeatPairsUnspent` with `mainnetPreBip34Repeats`: the coinbase outputs
    of blocks 91,722 and 91,812 were unspent before blocks 91,880 and
    91,842. Checking it needs the coin set at those heights, or the blocks
    between each pair. `Consensus/CoinbaseMaturityRepeats.lean` removes the
    second pair: 91,842 is 30 blocks after 91,812, within coinbase
    maturity, so on a valid chain the spendable outputs of 91,812's
    coinbase are still unspent there. Its restated mainnet results
    (`ValidChain.coreFresh_mainnet_of_preBip34DataMaturity`,
    `ValidChain.fresh_mainnet_of_preBip34DataMaturity`) assume
    `RepeatPairsUnspent` only for 91,722/91,880, 158 blocks apart.

  `RepeatPairsUnspent`, like `PreBip34CoinbaseRepeatsUnspent` and
  `CoinbaseNewOrOverwrites` (`Consensus/ChainFreshOutpoints.lean`), asks
  only for the outpoints created with a spendable scriptPubKey. Core's set
  never holds an outpoint whose output is unspendable
  (`ChainState.filteredOf_successors`), so without collisions a form over
  every created outpoint is false at any pair whose earlier coinbase has an
  unspendable output, even though BIP30 accepts that repeat.
  `Tests/PreBip34Coinbases.lean` checks the finding on a hand-built
  coinbase, and checks that the coinbases of 91,722 and 91,812 have no
  unspendable output, so on mainnet the restriction exempts nothing.

  Checked claims:

  * `ValidChain.coinbaseHeightPrefix_prefix_of_repeat`: on a valid chain
    without collisions, if the coinbase of a block at or above the BIP34
    height has the txid of another block's coinbase, that block's first
    scriptSig begins with the push of the later block's height.
  * `ValidChain.preBip34CoinbaseRepeatsUnspent`: on a valid chain without
    collisions, the four data facts give `PreBip34CoinbaseRepeatsUnspent`.
  * `ValidChain.coreFresh_mainnet_of_preBip34Data`,
    `ValidChain.fresh_mainnet_of_preBip34Data`: the mainnet freshness
    results with the mainnet data facts in place of
    `PreBip34CoinbaseRepeatsUnspent`.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- Every repeat of a coinbase wholly below the BIP34 height is a listed
pair: if block `m` and a later block `n`, both below the BIP34 height, have
coinbases with the same txid, then the pair of their heights
`(m + 1, n + 1)` is in `repeats`. Block `n` of `blocks` is at height
`n + 1`. -/
def PreBip34RepeatPairs (params : ChainParams) (blocks : List Block)
    (repeats : List (Nat × Nat)) : Prop :=
  ∀ m n (hmn : m < n) (hn : n < blocks.length), n + 1 < params.bip34Height →
    ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?, ∀ coinbase ∈ blocks[n].txs.val.head?,
      earlier.txid = coinbase.txid → (m + 1, n + 1) ∈ repeats

/-- At every listed pair of heights, the later block's coinbase creates, with
a spendable scriptPubKey, only outpoints that are in the coin set before
that block. -/
def RepeatPairsUnspent (params : ChainParams) (blocks : List Block)
    (repeats : List (Nat × Nat)) : Prop :=
  ∀ m n, (m + 1, n + 1) ∈ repeats → ∀ hn : n < blocks.length,
    ∀ coinbase ∈ blocks[n].txs.val.head?,
      ∀ entry ∈ coinbase.body.creates, entry.2.scriptPubKey.isUnspendable = false →
        entry.1 ∈ ((ChainState.genesis params).successors (blocks.take n)).utxos

/-- Every block below the BIP34 height whose first scriptSig begins with the
push of a height from the BIP34 height up to `bip34ImpliesBip30Limit` is
listed with that height: the pair (block height, indicated height) is in
`indications`. -/
def PreBip34Indications (params : ChainParams) (blocks : List Block)
    (indications : List (Nat × Nat)) : Prop :=
  ∀ m (hm : m < blocks.length), m + 1 < params.bip34Height →
    ∀ height, params.bip34Height ≤ height → height < params.bip34ImpliesBip30Limit →
      coinbaseHeightPrefix height <+: blocks[m].firstScriptSig → (m + 1, height) ∈ indications

/-- At every listed pair (block height, indicated height), the coinbases of
the two blocks have different txids. -/
def IndicatedCoinbasesDiffer (blocks : List Block) (indications : List (Nat × Nat)) : Prop :=
  ∀ m n, (m + 1, n + 1) ∈ indications → ∀ (hm : m < blocks.length) (hn : n < blocks.length),
    ∀ earlier ∈ blocks[m].txs.val.head?, ∀ coinbase ∈ blocks[n].txs.val.head?,
      earlier.txid ≠ coinbase.txid

/-- The mainnet blocks below the BIP34 height whose coinbase repeats an
earlier one, as (earlier height, repeating height): 91,880 repeats 91,722
and 91,842 repeats 91,812. -/
def mainnetPreBip34Repeats : List (Nat × Nat) := [(91722, 91880), (91812, 91842)]

/-- The mainnet blocks below the BIP34 height whose coinbase indicates a
height from the BIP34 height up to 1,983,702, as (block height, indicated
height): block 176,684 indicates 490,897. -/
def mainnetPreBip34Indications : List (Nat × Nat) := [(176684, 490897)]

section Chain

variable {pow : PowParams} {params : ChainParams} {genesis : Block} {blocks : List Block}

/-- The state before block `n` of a chain has next height `n + 1`. -/
private theorem height_take {n : Nat} (hn : n ≤ blocks.length) :
    ((ChainState.genesis params).successors (blocks.take n)).height = n + 1 := by
  rw [ChainState.height_successors, List.length_take, Nat.min_eq_left hn]
  change 1 + n = n + 1
  omega

/-- On a valid chain without collisions, if the coinbase of block `n`, at a
height `n + 1` at or above the BIP34 height, has the txid of the coinbase of
block `m`, then the first scriptSig of block `m` begins with the push of
`n + 1`. -/
theorem ValidChain.coinbaseHeightPrefix_prefix_of_repeat
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val)) {m n : Nat}
    (hm : m < blocks.length) (hn : n < blocks.length) (hheight : params.bip34Height ≤ n + 1)
    {earlier coinbase : Tx} (hearlier : earlier ∈ blocks[m].txs.val.head?)
    (hcoinbase : coinbase ∈ blocks[n].txs.val.head?) (htxid : earlier.txid = coinbase.txid) :
    coinbaseHeightPrefix (n + 1) <+: blocks[m].firstScriptSig := by
  obtain ⟨restm, hrestm⟩ := List.head?_eq_some_iff.mp hearlier
  obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hcoinbase
  have hbody := hcollision.body_eq
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem hm, by rw [hrestm]; exact List.mem_cons_self⟩)
    (List.mem_flatMap.mpr ⟨_, List.getElem_mem hn, by rw [hrest]; exact List.mem_cons_self⟩)
    htxid
  have hscript : blocks[m].firstScriptSig = blocks[n].firstScriptSig := by
    simp [Block.firstScriptSig, hrestm, hrest, hbody]
  have hprefix := (coinbaseHeightRule_holds_iff params _
    (by rw [height_take hn.le]; exact hheight)).mp (h.2.getElem n hn).coinbaseHeight
  rw [height_take hn.le] at hprefix
  rw [hscript]
  exact hprefix

/-- On a valid chain without collisions, if every repeat of a coinbase
wholly below the BIP34 height is a listed pair, every listed pair recreates
only unspent outpoints, every coinbase below the BIP34 height indicating a
height from the BIP34 height up to the limit is a listed indication, and
at every listed indication the two coinbases have different txids, then
below the limit a block whose coinbase repeats a coinbase from below the
BIP34 height recreates, with a spendable output, only unspent outpoints. -/
theorem ValidChain.preBip34CoinbaseRepeatsUnspent
    (h : ValidChain pow params (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    {repeats indications : List (Nat × Nat)}
    (hrepeats : PreBip34RepeatPairs params blocks repeats)
    (hunspent : RepeatPairsUnspent params blocks repeats)
    (hindications : PreBip34Indications params blocks indications)
    (hdiffer : IndicatedCoinbasesDiffer blocks indications) :
    PreBip34CoinbaseRepeatsUnspent params blocks := by
  intro m n hmn hn hlimit hlow earlier hearlier coinbase hcoinbase htxid
  by_cases hbelow : n + 1 < params.bip34Height
  · exact hunspent m n (hrepeats m n hmn hn hbelow earlier hearlier coinbase hcoinbase htxid)
      hn coinbase hcoinbase
  · have hm : m < blocks.length := by omega
    have hprefix := h.coinbaseHeightPrefix_prefix_of_repeat hcollision hm hn (by omega)
      hearlier hcoinbase htxid
    have hlisted := hindications m hm hlow (n + 1) (by omega) hlimit hprefix
    exact absurd htxid (hdiffer m n hlisted hm hn earlier hearlier coinbase hcoinbase)

end Chain

/-- On a valid mainnet chain without collisions, under the mainnet data
facts about coinbases below the BIP34 height (the repeats are the pairs
91,722/91,880 and 91,812/91,842, each recreating only unspent outpoints
where its output is spendable;
the only indication from the BIP34 height up to the limit is block 176,684's
of 490,897, and those two coinbases have different txids), no transaction
after the first of any block creates an outpoint that Core's running set
holds after the transaction's spends. -/
theorem ValidChain.coreFresh_mainnet_of_preBip34Data {pow : PowParams} {genesis : Block}
    {blocks : List Block} (h : ValidChain pow ChainParams.mainnet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.mainnet blocks mainnetPreBip34Repeats)
    (hunspent : RepeatPairsUnspent ChainParams.mainnet blocks mainnetPreBip34Repeats)
    (hindications : PreBip34Indications ChainParams.mainnet blocks mainnetPreBip34Indications)
    (hdiffer : IndicatedCoinbasesDiffer blocks mainnetPreBip34Indications) {n : Nat}
    (hn : n < blocks.length) :
    ∀ i (hi : i < blocks[n].txs.val.length), 0 < i →
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos
          |>.applyTxsCore ((ChainState.genesis ChainParams.mainnet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.coreFresh_mainnet hcollision
    (h.preBip34CoinbaseRepeatsUnspent hcollision hrepeats hunspent hindications hdiffer) hn

/-- On a valid mainnet chain without collisions, under the same mainnet
data facts, a block whose coinbase does not have the txid of an earlier
block's coinbase creates no outpoint that the tree's running set holds after
the creating transaction's spends. -/
theorem ValidChain.fresh_mainnet_of_preBip34Data {pow : PowParams} {genesis : Block}
    {blocks : List Block} (h : ValidChain pow ChainParams.mainnet (genesis :: blocks))
    (hcollision : NoTxidCollision (blocks.flatMap fun b => b.txs.val))
    (hrepeats : PreBip34RepeatPairs ChainParams.mainnet blocks mainnetPreBip34Repeats)
    (hunspent : RepeatPairsUnspent ChainParams.mainnet blocks mainnetPreBip34Repeats)
    (hindications : PreBip34Indications ChainParams.mainnet blocks mainnetPreBip34Indications)
    (hdiffer : IndicatedCoinbasesDiffer blocks mainnetPreBip34Indications) {n : Nat}
    (hn : n < blocks.length)
    (hfirst : ∀ m (hm : m < n), ∀ earlier ∈ (blocks[m]'(by omega)).txs.val.head?,
      ∀ coinbase ∈ blocks[n].txs.val.head?, earlier.txid ≠ coinbase.txid) :
    ∀ i (hi : i < blocks[n].txs.val.length),
      ∀ o ∈ blocks[n].txs.val[i].body.creates.map Prod.fst,
        o ∉ ((((ChainState.genesis ChainParams.mainnet).successors (blocks.take n)).utxos
          |>.applyTxs ((ChainState.genesis ChainParams.mainnet).successors
            (blocks.take n)).height (blocks[n].txs.val.take i))
          |>.spend blocks[n].txs.val[i].body.spends) :=
  h.fresh_mainnet hcollision
    (h.preBip34CoinbaseRepeatsUnspent hcollision hrepeats hunspent hindications hdiffer) hn hfirst

end BtcLean.Consensus
