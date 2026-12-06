import BtcLean.Consensus.ChainState
import BtcLean.Consensus.HeaderChain.Rule
import BtcLean.Consensus.SignetSolution
import BtcLean.Consensus.BlockCheck
import BtcLean.Consensus.CoinbaseHeight
import BtcLean.Consensus.BlockFinality
import BtcLean.Consensus.Bip30
import BtcLean.Consensus.BlockInputs
import BtcLean.Consensus.BlockCoreView
import BtcLean.Consensus.SequenceLocks
import BtcLean.Consensus.BlockSigOpsConnect
import BtcLean.Consensus.Rule.Composition
import BtcLean.Script.Spend.Block
import BtcLean.Script.Spend.Unspendable
/-!
  # Connecting a block onto a chain state

  `BlockConnects pow params s b` is the conjunction of every rule Bitcoin
  Core v28.0 enforces when it accepts block `b` onto the tip of the chain
  state `s` and connects it: the header rule of `AcceptBlockHeader`, the
  checks of `CheckBlock` and `ContextualCheckBlock`, and those of
  `ConnectBlock` (`src/validation.cpp`). The two checks only some networks
  make are conjuncts too, and hold for every block where they do not
  apply: the BIP94 timewarp check is part of the header rule and reads
  `pow.enforceBip94`, and the signet block-solution rule
  (`signetSolutionRule`) reads `params.signetChallenge`. Each conjunct is an existing rule,
  used unchanged; this module only fixes the inputs each one reads from the
  state: the height `s.height` (the number of headers, so
  `pindexPrev->nHeight + 1`), the previous headers `s.headers` (tip-first,
  the parent first), and Core's coin set `s.utxos`.

  `connectBlock pow params s b` returns `some (s.successor b)` exactly when
  `BlockConnects` holds (`connectBlock_eq_some_iff`). It runs the rules of
  `blockConnectsRules` in order and stops at the first that fails;
  `connectBlockVerdict` returns that rule's name instead of `none`
  (`connectBlockVerdict_eq_error_first`). The
  order follows Core's (header, `CheckBlock`, `ContextualCheckBlock`, then
  `ConnectBlock`), but Core interleaves its per-transaction checks inside
  one loop, so for a block that breaks two rules the name reported here can
  differ from Core's reject string. Only the verdict is specified.

  ## The genesis block

  The genesis block is never connected. Core returns from `ConnectBlock`
  before touching the coins view when the block's hash is the genesis hash
  (`validation.cpp:2451-2455`), and the chain starts from
  `ChainState.genesis`: the genesis header with an empty coin set. Here
  `connectBlock` is applied only to the blocks above genesis; the fold of
  `Consensus/ValidChain.lean` starts from `ChainState.genesis`. A block above
  genesis whose header hashes to the genesis hash would also be skipped by
  Core's test; that needs a double-SHA-256 collision with the genesis header
  or a header whose hash is the zero previous-block hash of genesis, and is
  not modelled.

  ## The coin set inside the block

  The rules that read the coins a transaction spends read them from Core's
  running view: the set before the block with the transactions before it
  applied by Core's action `UtxoSet.applyCore`, computed by
  `UtxoSet.blockSpentCoinsCore?` (`Consensus/BlockCoreView.lean`). The input
  checks read the same view (`BlockInputsValidCore`), and the successor's
  coin set is the same fold over the whole block (`UtxoSet.applyTxsCore`).
  So the in-block set is Core's by definition. A spend of an unspendable
  output created earlier in the same block finds no coin and fails the
  input checks, as in Core (`bad-txns-inputs-missingorspent`). Where BIP30
  is skipped and an unspendable output recreates an unspent outpoint (a
  repeated txid), Core's `AddCoin` returns before its overwrite test
  (`src/coins.cpp:72`, before `:80-82`) and keeps the old coin, and so does
  `applyCore`; a later spend of that outpoint in the same block reads the
  old coin in both.

  The rules over (UTXO set, block) of the modules below, such as
  `blockFeesUtxoRule` and `Script.connectBlockScriptsUtxoRule`, thread the
  tree's uniform action `UtxoSet.apply` instead, which also inserts
  unspendable outputs. `BlockConnects.blockSpentCoins?_eq_core` relates the
  two: for a block that connects onto a set holding no unspendable coin
  (which every state reached from `ChainState.genesis` is,
  `ChainState.filteredOf_successors`), when every transaction creates no
  outpoint the tree's running set holds after its spends, the tree's
  computation gives the same coin lists. The excluded case is the recreated
  outpoint above, where the tree's set holds the unspendable output and its
  script rule rejects the later spend. The freshness hypothesis is derived
  in `Consensus/BlockFreshOutpoints.lean` where BIP30 is enforced, and over
  a valid chain in `Consensus/ChainFreshOutpoints.lean`.
  `BlockConnects.spentCoins_spendable`
  states that in a block that connects every coin a transaction spends has
  a spendable scriptPubKey.

  ## Coverage of the acceptance checks

  The table lists the checks Bitcoin Core v28.0 makes when it accepts a
  block: those of `AcceptBlockHeader`, `CheckBlock`,
  `ContextualCheckBlock` and `ConnectBlock`, and of chain selection
  (`src/validation.cpp`), 44 rows in all, with the conjunct of
  `BlockConnects` that covers each, or why none does. Rows 8 and 12 are
  made only on BIP94 networks and on signet; the other rows are mainnet's.

  | # | Core check | Covered by |
  |---|---|---|
  | 1 | `duplicate` (block index lookup) | not covered: a cache, not consensus |
  | 2 | `high-hash` | `header` (`proofOfWorkRule`) |
  | 3 | `prev-blk-not-found` | `header` (`linkRule`) |
  | 4 | `bad-prevblk` | `ValidChain`: the state is reached only through connected parents |
  | 5 | `bad-diffbits` | `header` (`getNextWorkRequired`) |
  | 6 | `bad-fork-prior-to-checkpoint` | not covered: local option |
  | 7 | `time-too-old` | `header` (median time past) |
  | 8 | `time-timewarp-attack` | `header` (`timewarpRule`; accepts every header with BIP94 off) |
  | 9 | `time-too-new` | not covered: reads the node clock (`futureTimeRule` exists separately) |
  | 10 | `bad-version` | `header` (`versionRule`) |
  | 11 | `too-little-chainwork` | not covered: local anti-DoS |
  | 12 | `bad-signet-blksig` | `signet` (`signetSolutionRule`; holds for every block off signet) |
  | 13 | `bad-txnmrklroot` | `stateless` (`MerkleChecked`) |
  | 14 | `bad-txns-duplicate` | `stateless` (`MerkleChecked`, Core's mutation flag) |
  | 15 | `bad-blk-length` | `stateless` |
  | 16 | `bad-cb-missing` | `stateless` |
  | 17 | `bad-cb-multiple` | `stateless` |
  | 18 | `CheckTransaction` on every transaction | `stateless` |
  | 19 | `bad-blk-sigops` (legacy count) | `stateless` |
  | 20 | `bad-txns-nonfinal` (`IsFinalTx`, BIP113 cutoff) | `finality` |
  | 21 | `bad-cb-height` (BIP34) | `coinbaseHeight` |
  | 22 | `bad-witness-nonce-size` | `stateless` (witness rule) |
  | 23 | `bad-witness-merkle-match` | `stateless` (witness rule) |
  | 24 | `unexpected-witness` | `stateless` (witness rule) |
  | 25 | `bad-blk-weight` | `stateless` |
  | 26 | genesis is not connected | `ChainState.genesis` |
  | 27 | assumevalid skips scripts | not covered: local; `scripts` always runs |
  | 28 | `bad-txns-BIP30` | `bip30` (by Core's schedule; real blocks 91,722 to 363,725 tested) |
  | 29a-e | `CheckTxInputs` (missing, maturity, value ranges, fee) | `inputs` |
  | 30 | `bad-txns-accumulated-fee-outofrange` | `fees` |
  | 31 | `bad-txns-nonfinal` (BIP68) | `sequenceLocks` |
  | 32 | `bad-blk-sigops` (cost) | `sigOpCost` |
  | 33 | script verification, `GetBlockScriptFlags` | `scripts` |
  | 34 | `UpdateCoins` | `ChainState.successor` (see below) |
  | 35 | `bad-cb-amount` | `coinbaseAmount` |
  | 36 | undo data | not covered: not consensus |
  | 37 | `GetBlockProof` | `chainWork` in `PreferredBlockChain` |
  | 38 | `nChainWork` | `chainWork`, unbounded (below `2 ^ 256` it equals Core's) |
  | 39 | `CBlockIndexWorkComparator` | `Preferred`: work only; ties are local |
  | 40 | `FindMostWorkChain` | `PreferredBlockChain` over `ValidChain` |
  | 41 | `ActivateBestChain`, `InvalidateBlock`, `PreciousBlock` | not covered: local |
  | 42 | `nMinimumChainWork`, low-work skip | not covered: local |
  | 43 | buried deployment heights | `ChainParams`, `ScriptFlagParams`, `HeaderVersionParams` |
  | 44 | version bits | not needed: no v28.0 mainnet rule reads them |

  Script flags (row 33) are derived by height and hash, not supplied: the
  `scripts` and `sigOpCost` conjuncts use `ScriptFlagParams.blockScriptFlags`
  at `s.height` and the block's hash, which transcribes `GetBlockScriptFlags`
  (`validation.cpp:2361-2400`): P2SH, WITNESS and TAPROOT from genesis,
  DERSIG from 363,725, CHECKLOCKTIMEVERIFY from 388,381, CHECKSEQUENCEVERIFY
  from 419,328, NULLDUMMY from 481,824, and the two exception blocks (the
  BIP16 block with no flags, the Taproot block without TAPROOT). Both
  exception blocks connect in `Tests/SoftForkBlocks.lean` and fail
  `scripts` with the exceptions removed.

  Known differences from Core that this statement does not remove:

  * Row 34, conditionally: where BIP30 is not checked (on the chain
    through `BIP34Hash`, below 1,983,702), a non-coinbase transaction
    recreating an unspent outpoint with a spendable output would make
    Core's `AddCoin` throw (`src/coins.cpp:80-82`) when the old coin is in
    the block's view cache, for example created earlier in the block, so
    Core would stop instead of rejecting; when the old coin is not in that
    cache `AddCoin` raises nothing there. Here the coin is replaced in
    either case. On a valid chain
    this does not happen under two named hypotheses
    (`ValidChain.coreFresh`, `Consensus/ChainFreshOutpoints.lean`): no two
    of the chain's transactions collide under double SHA-256
    (`NoTxidCollision`), and below 1,983,702 a block whose coinbase repeats
    a coinbase from below the BIP34 height recreates only unspent outpoints
    (`PreBip34CoinbaseRepeatsUnspent`). The second is derived
    (`ValidChain.preBip34CoinbaseRepeatsUnspent`,
    `Consensus/PreBip34CoinbaseRepeats.lean`) from BIP34, which forces a
    repeat at or above the BIP34 height to be at the height the earlier
    coinbase indicates, and four named data facts: the repeats wholly
    below the BIP34 height are 91,722/91,880 and 91,812/91,842 (assumed),
    each recreating only unspent outpoints (assumed, as Core's comment
    states, for 91,722/91,880; for 91,812/91,842, 30 blocks apart, it
    follows from coinbase maturity once every output of block 91,812's
    coinbase is spendable, which is checked on the real block:
    `ValidChain.coreFresh_mainnet_of_preBip34DataMaturity`,
    `Consensus/CoinbaseMaturityRepeats.lean`), the only indication from
    the BIP34 height up to 1,983,702 is block 176,684's of 490,897
    (assumed; checking it needs every coinbase below 227,931), and the
    coinbases of 176,684 and 490,897 differ (checked on the real blocks in
    `Tests/PreBip34Coinbases.lean`). The difference remains only for a
    chain that breaks one of these. The same recreation with an
    unspendable output is not a difference: Core and `applyCore` both keep
    the old coin.
  * Row 9: `time-too-new` (`validation.cpp:4199-4200`) reads the node's
    clock, so `BlockConnects` does not check it: a block whose time is more
    than two hours past the validating node's clock connects here, while
    Core rejects it until its clock catches up. `futureTimeRule` states the
    check separately.
  * Row 27: by default Core skips `CheckInputScripts` for a block that is an
    ancestor of the assumevalid block and of the best header, when the best
    header has the minimum chain work and lies more than two weeks of
    equivalent work above the block (`validation.cpp:2457-2486`, `:2664`);
    the `scripts` conjunct always runs. A block with an invalid script in
    that range is accepted by a default Core node and rejected here.
  * Rows 1-11 are checked when a block is connected, not when its header
    arrives; Core checks the header first and the block later, and the
    verdict on a block is the same.

  ## What the theorems establish

  The `iff` theorems below relate the executable checker `connectBlock` to
  the statement `BlockConnects`. Neither is proved equal to Core:
  `BlockConnects` agrees with Core by transcription, each conjunct cited to
  the Core source it transcribes, and by tests. `Tests/MainnetFold.lean`
  folds `connectBlock` over the real mainnet blocks 1 to 14,131, through
  the checker `fastConnectBlockVerdict` proved equal to it
  (`ConnectBlockFast.lean`), where every block must connect.
  `Tests/SoftForkBlocks.lean` connects real blocks at the heights the fold
  does not reach: the BIP30 exceptions 91,842 and 91,880 and the blocks
  whose coinbases they repeat, the flag exceptions 170,060 and 692,261,
  227,930 and 227,931 (BIP34), 363,725 (DERSIG), 388,381
  (CHECKLOCKTIMEVERIFY) and 419,328 (CSV), each from a state holding the
  real headers its rules read and only the coins it spends, with one
  mutation per block. The activation blocks themselves hold no spend the
  new rule decides, so three later blocks isolate the rules: at 388,383 a
  real signature re-encoded outside strict DER fails with `SIG_DER`, at
  388,432 a lowered lock time fails `OP_CHECKLOCKTIMEVERIFY`, and at
  419,464 a changed sequence number fails `OP_CHECKSEQUENCEVERIFY` or
  BIP68, each over a header forged at minimum difficulty, since a changed
  transaction cannot keep the real proof of work. Block 481,824 (SegWit)
  connects through the composed rule in `Tests/Block481824Connect.lean`,
  with its coins recorded at height 0, and also runs one rule at a time,
  outside a chain state: the codec, the stateless rule (merkle root,
  witness commitment, size, weight, legacy signature operations), BIP34
  and finality; block 769,436 runs the script, fee and coinbase-amount
  rules the same way. All rules also run on the synthetic chain of
  `Tests/ConnectBlock.lean`.

  The freshness hypothesis of `BlockConnects.blockSpentCoins?_eq_core` is
  not left to the caller. Every transaction's output bound comes from the
  block (`BlockConnects.outputs_length_le`). Freshness itself follows,
  where BIP30 is enforced, from the block and `NoTxidCollision` over its
  transactions (`BlockConnects.fresh_of_bip30Enforced`), and over a valid
  chain, for every block whose coinbase does not repeat an earlier
  coinbase, from `NoTxidCollision` over the chain's transactions and
  `PreBip34CoinbaseRepeatsUnspent` (`ValidChain.fresh`). Both are
  hypotheses, never axioms: the first is collision resistance restricted
  to the given transactions, the second a fact about which blocks below
  1,983,702 repeat a coinbase from before BIP34, reduced in
  `Consensus/PreBip34CoinbaseRepeats.lean` to four named data facts about
  mainnet coinbases. A repeated coinbase is excluded because it does
  recreate unspent outpoints at blocks 91,842 and 91,880, which Core
  permits for coinbases.

  Checked claims:

  * `blockConnectsRule_holds_iff`: the bundled rule holds exactly when
    `BlockConnects` holds.
  * `connectBlock_eq_some_iff`: `connectBlock` returns `some s'` exactly
    when the block connects and `s'` is the successor state.
  * `connectBlock_eq_none_iff`: `connectBlock` returns `none` exactly when
    the block does not connect.
  * `connectBlockVerdict_eq_error`: when the verdict is an error, it names a
    rule of the bundle that fails.
  * `connectBlockVerdict_eq_error_first`: when the verdict is an error, it
    names the first rule of the bundle that fails; every rule before it
    passes.
  * `BlockConnects.spentCoins_spendable`: in a block that connects, every
    coin a transaction spends has a spendable scriptPubKey.
  * `BlockConnects.supplyPremises`: a block that connects satisfies the
    premises of the supply bound under Core's fold,
    `BlockSupplyPremisesCore`.
  * `BlockConnects.totalValue_successor_le`: connecting a block raises the
    total value of the coin set by at most the subsidy at its height.
  * `BlockConnects.outputs_length_le`: every transaction of a block that
    connects has at most `2 ^ 32` outputs.
  * `BlockConnects.blockSpentCoins?_eq_core`: for a block that connects onto
    a set without unspendable coins, with fresh created outpoints, the
    tree's coin lists `UtxoSet.blockSpentCoins?` are the ones the rules
    read.
-/

namespace BtcLean.Consensus

open BtcLean.Consensus.Pow

/-- What the rules of a block read: the chain state, the block, and the coin
lists `UtxoSet.blockSpentCoinsCore?` computes for the block from the state's
coin set through Core's running view, computed once. -/
abbrev ConnectInput := ChainState × Block × Option (List (List Coin))

/-- The input the rules of `b` on `s` read, with the coin lists computed from
the state's coin set at the state's next height through Core's running
view. -/
def connectInput (s : ChainState) (b : Block) : ConnectInput :=
  (s, b, s.utxos.blockSpentCoinsCore? s.height b.txs.val)

/-- A rule over (state, block) as a rule over the connect input. -/
def Rule.onBlock {α : Type*} (rule : Rule α) (project : ChainState × Block → α) :
    Rule ConnectInput :=
  Rule.contramap (fun input => project (input.1, input.2.1)) rule

/-- A rule over (state, block) whose rule depends on the state, such as a rule
indexed by the height, as a rule over the connect input. -/
def Rule.onBlockAt {α : Type*} (family : ChainState → Rule α)
    (project : ChainState × Block → α) : Rule ConnectInput where
  Holds input := (family input.1).Holds (project (input.1, input.2.1))
  check input := (family input.1).check (project (input.1, input.2.1))
  check_iff input := (family input.1).check_iff (project (input.1, input.2.1))

/-- A rule over (coin lists, something the state and block determine) as a
rule over the connect input: the coin lists exist and the rule holds on them.
Its check reads the coin lists of the input, computed once. -/
def Rule.onCoins {α : Type*} (family : ChainState → Rule (List (List Coin) × α))
    (project : ChainState × Block → α) : Rule ConnectInput where
  Holds input := ∃ spentCoins ∈ input.2.2,
    (family input.1).Holds (spentCoins, project (input.1, input.2.1))
  check input := match input.2.2 with
    | some spentCoins => (family input.1).check (spentCoins, project (input.1, input.2.1))
    | none => false
  check_iff input := by
    cases input.2.2 <;> simp [(family input.1).check_iff]

/-- The BIP68 rule over (height, previous headers tip-first, UTXO set before
the block, block), over the tree's running set: the coin lists computed from
the set with `UtxoSet.blockSpentCoins?` exist and `sequenceLocksRule` holds on them. -/
def sequenceLocksUtxoRule (params : ChainParams) :
    Rule (Nat × List BlockHeader × UtxoSet × Block) where
  Holds input := ∃ spentCoins ∈ input.2.2.1.blockSpentCoins? input.1 input.2.2.2.txs.val,
    (sequenceLocksRule params).Holds (input.1, input.2.1, input.2.2.2, spentCoins)
  check input := match input.2.2.1.blockSpentCoins? input.1 input.2.2.2.txs.val with
    | some spentCoins =>
      (sequenceLocksRule params).check (input.1, input.2.1, input.2.2.2, spentCoins)
    | none => false
  check_iff input := by
    cases input.2.2.1.blockSpentCoins? input.1 input.2.2.2.txs.val <;>
      simp [(sequenceLocksRule params).check_iff]

/-- The header chain parameters the header rule reads, built from the
proof-of-work parameters and the chain parameters. -/
abbrev headerParams (pow : PowParams) (params : ChainParams) : HeaderChainParams :=
  HeaderChainParams.ofChainParams pow params

/-- Block `b` may be connected onto the chain state `s` under the
proof-of-work parameters `pow` and the chain parameters `params`: every rule
Bitcoin Core v28.0 enforces when it accepts and connects a block, each at the
height `s.height`, with the previous headers `s.headers` and Core's coin set
`s.utxos`. The rules that read the coins a transaction spends read them from
Core's running view inside the block, `UtxoSet.blockSpentCoinsCore?`. -/
structure BlockConnects (pow : PowParams) (params : ChainParams) (s : ChainState) (b : Block) :
    Prop where
  /-- `AcceptBlockHeader`: the header extends the tip, its proof of work
  holds, and `ContextualCheckBlockHeader` holds (`bad-diffbits`,
  `time-too-old`, `time-timewarp-attack` under BIP94, `bad-version`). -/
  header : (headerParams pow params).headerRule.Holds (s.headers, b.header)
  /-- `bad-signet-blksig`: on a signet, the block carries a solution to the
  challenge (`CheckSignetBlockSolution`); without a challenge in the
  parameters, as on every other network, this holds for every block. -/
  signet : (signetSolutionRule params).Holds b
  /-- `CheckBlock` without the header (merkle root and mutation, length,
  coinbase position, `CheckTransaction`, legacy signature operations) and
  the witness and weight checks of `ContextualCheckBlock`. -/
  stateless : (blockStatelessRule params.scriptFlags.segwitHeight).Holds (s.height, b)
  /-- `bad-cb-height`: from the BIP34 height, the coinbase begins with the
  height. -/
  coinbaseHeight : (coinbaseHeightRule params).Holds (s.height, b)
  /-- `bad-txns-nonfinal`: every transaction passes `IsFinalTx` with the
  BIP113 cutoff. -/
  finality : (blockFinalityRule params).Holds (s.height, s.headers, b)
  /-- `bad-txns-BIP30`: where enforced, no output overwrites a coin of the
  set before the block. -/
  bip30 : (bip30Rule params).Holds (s.headers, s.utxos, b)
  /-- `CheckTxInputs` on every non-coinbase transaction, against Core's
  running view: inputs present and mature, values in range, inputs covering
  outputs, fee in range. -/
  inputs : (blockInputsCoreRule s.height).Holds (s.utxos, b)
  /-- `bad-txns-accumulated-fee-outofrange`: Core's coin lists exist and the
  fee sum is in range. -/
  fees : ∃ spentCoins ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val,
    blockFeesRule.Holds (spentCoins, b.txs.val)
  /-- `bad-txns-nonfinal` (BIP68): Core's coin lists exist and every
  non-coinbase transaction passes `SequenceLocks`. -/
  sequenceLocks : ∃ spentCoins ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val,
    (sequenceLocksRule params).Holds (s.height, s.headers, b, spentCoins)
  /-- `bad-blk-sigops`: Core's coin lists exist and the signature-operation
  cost under the block's flags is at most 80,000. -/
  sigOpCost : ∃ spentCoins ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val,
    (connectBlockSigOpCostRule params.scriptFlags s.height).Holds (spentCoins, b)
  /-- `CheckInputScripts`: Core's coin lists exist and every input of every
  non-coinbase transaction passes `scriptCheck` under the block's flags. -/
  scripts : ∃ spentCoins ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val,
    (Script.connectBlockScriptsRule params.scriptFlags s.height).Holds (spentCoins, b)
  /-- `bad-cb-amount`: Core's coin lists exist and the coinbase pays at most
  the fees plus the subsidy. -/
  coinbaseAmount : ∃ spentCoins ∈ s.utxos.blockSpentCoinsCore? s.height b.txs.val,
    (coinbaseAmountRule params s.height).Holds (spentCoins, b)

/-- The rules of `BlockConnects` over the connect input, each with a name, in
Core's order: header, `CheckBlock`, `ContextualCheckBlock`, `ConnectBlock`.
The rules that read coin lists read the ones in the input. -/
def blockConnectsRules (pow : PowParams) (params : ChainParams) :
    List (String × Rule ConnectInput) :=
  [("header", Rule.onBlock (headerParams pow params).headerRule
      fun input => (input.1.headers, input.2.header)),
    ("bad-signet-blksig", Rule.onBlock (signetSolutionRule params) fun input => input.2),
    ("stateless", Rule.onBlock (blockStatelessRule params.scriptFlags.segwitHeight)
      fun input => (input.1.height, input.2)),
    ("bad-cb-height", Rule.onBlock (coinbaseHeightRule params)
      fun input => (input.1.height, input.2)),
    ("bad-txns-nonfinal", Rule.onBlock (blockFinalityRule params)
      fun input => (input.1.height, input.1.headers, input.2)),
    ("bad-txns-BIP30", Rule.onBlock (bip30Rule params)
      fun input => (input.1.headers, input.1.utxos, input.2)),
    ("inputs", Rule.onBlockAt (fun s => blockInputsCoreRule s.height)
      fun input => (input.1.utxos, input.2)),
    ("bad-txns-accumulated-fee-outofrange", Rule.onCoins (fun _ => blockFeesRule)
      fun input => input.2.txs.val),
    ("bad-txns-nonfinal (BIP68)", Rule.onCoins
      (fun s => Rule.contramap
        (fun input => (s.height, s.headers, input.2, input.1)) (sequenceLocksRule params))
      fun input => input.2),
    ("bad-blk-sigops", Rule.onCoins
      (fun s => connectBlockSigOpCostRule params.scriptFlags s.height) fun input => input.2),
    ("scripts", Rule.onCoins
      (fun s => Script.connectBlockScriptsRule params.scriptFlags s.height) fun input => input.2),
    ("bad-cb-amount", Rule.onCoins (fun s => coinbaseAmountRule params s.height)
      fun input => input.2)]

/-- Every rule of `BlockConnects` as one rule over the connect input. -/
def blockConnectsRule (pow : PowParams) (params : ChainParams) : Rule ConnectInput :=
  Rule.all ((blockConnectsRules pow params).map Prod.snd)

/-- The bundled rule holds on the connect input of a state and block exactly
when the block connects onto the state. -/
theorem blockConnectsRule_holds_iff (pow : PowParams) (params : ChainParams) (s : ChainState)
    (b : Block) :
    (blockConnectsRule pow params).Holds (connectInput s b) ↔ BlockConnects pow params s b := by
  simp only [blockConnectsRule, Rule.all, blockConnectsRules, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Whether a block connects onto a state is decidable. -/
instance instDecidableBlockConnects (pow : PowParams) (params : ChainParams) (s : ChainState)
    (b : Block) : Decidable (BlockConnects pow params s b) :=
  decidable_of_iff _ (((blockConnectsRule pow params).check_iff (connectInput s b)).trans
    (blockConnectsRule_holds_iff pow params s b))

/-- Run the rules of `BlockConnects` in order on the connect input: the
successor state when they all pass, and otherwise the name of the first rule
that fails. -/
def connectBlockVerdict (pow : PowParams) (params : ChainParams) (s : ChainState) (b : Block) :
    Except String ChainState :=
  let input := connectInput s b
  match (blockConnectsRules pow params).find? (fun rule => !rule.2.check input) with
  | some rule => .error rule.1
  | none => .ok (s.successor b)

/-- Connect a block onto a chain state: the successor state when the block
connects, and `none` otherwise. -/
def connectBlock (pow : PowParams) (params : ChainParams) (s : ChainState) (b : Block) :
    Option ChainState :=
  (connectBlockVerdict pow params s b).toOption

/-- No rule of the bundle fails exactly when the block connects. -/
private theorem find?_eq_none_iff (pow : PowParams) (params : ChainParams) (s : ChainState)
    (b : Block) :
    (blockConnectsRules pow params).find? (fun rule => !rule.2.check (connectInput s b)) = none ↔
      BlockConnects pow params s b := by
  rw [List.find?_eq_none, ← blockConnectsRule_holds_iff, ← Rule.check_iff]
  simp only [Bool.not_eq_true', Bool.not_eq_false, blockConnectsRule, Rule.all, List.all_map,
    List.all_eq_true, Function.comp_apply]

/-- `connectBlock` returns `some s'` exactly when the block connects onto the
state and `s'` is the successor state: the block's header on top of the
headers, and the block's transactions applied to Core's coin set at the
state's next height. -/
theorem connectBlock_eq_some_iff (pow : PowParams) (params : ChainParams) (s s' : ChainState)
    (b : Block) :
    connectBlock pow params s b = some s' ↔ BlockConnects pow params s b ∧ s' = s.successor b := by
  rw [← find?_eq_none_iff]
  unfold connectBlock connectBlockVerdict
  dsimp only
  cases h : (blockConnectsRules pow params).find? (fun rule => !rule.2.check (connectInput s b))
    with
  | some rule => simp [Except.toOption]
  | none => simp [Except.toOption, eq_comm]

/-- `connectBlock` returns `none` exactly when the block does not connect onto
the state. -/
theorem connectBlock_eq_none_iff (pow : PowParams) (params : ChainParams) (s : ChainState)
    (b : Block) : connectBlock pow params s b = none ↔ ¬ BlockConnects pow params s b := by
  rw [← find?_eq_none_iff]
  unfold connectBlock connectBlockVerdict
  dsimp only
  cases h : (blockConnectsRules pow params).find? (fun rule => !rule.2.check (connectInput s b))
    with
  | some rule => simp [Except.toOption]
  | none => simp [Except.toOption]

/-- When the verdict is an error, it names a rule of the bundle whose check
fails on the state and block. -/
theorem connectBlockVerdict_eq_error {pow : PowParams} {params : ChainParams} {s : ChainState}
    {b : Block} {name : String} (h : connectBlockVerdict pow params s b = .error name) :
    ∃ rule, (name, rule) ∈ blockConnectsRules pow params ∧
      rule.check (connectInput s b) = false := by
  unfold connectBlockVerdict at h
  dsimp only at h
  split at h
  · rename_i found hfound
    cases h
    have hmem := List.mem_of_find?_eq_some hfound
    have hfail := List.find?_some hfound
    exact ⟨found.2, hmem, by simpa using hfail⟩
  · cases h

/-- When the verdict is an error, it names the first rule of the bundle whose
check fails: the bundle splits into the rules before it, all of whose checks
pass, that rule, whose check fails, and the rules after it. -/
theorem connectBlockVerdict_eq_error_first {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} {name : String}
    (h : connectBlockVerdict pow params s b = .error name) :
    ∃ before rule after, blockConnectsRules pow params = before ++ (name, rule) :: after ∧
      rule.check (connectInput s b) = false ∧
      ∀ earlier ∈ before, earlier.2.check (connectInput s b) = true := by
  unfold connectBlockVerdict at h
  dsimp only at h
  split at h
  · rename_i found hfound
    cases h
    obtain ⟨hfail, before, after, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp hfound
    refine ⟨before, found.2, after, hsplit, by simpa using hfail, fun earlier hearlier => ?_⟩
    simpa using hbefore earlier hearlier
  · cases h

/-- In a block that connects, every coin a non-coinbase transaction spends,
as `UtxoSet.blockSpentCoinsCore?` computes it from the state's coin set, has
a spendable scriptPubKey: the script rule rejects any spend of an
unspendable one. -/
theorem BlockConnects.spentCoins_spendable {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    {spentCoins : List (List Coin)}
    (hcoins : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins) :
    ∀ coins tx, (coins, tx) ∈ spentCoins.zip b.txs.val → ¬ tx.Coinbase →
      ∀ coin ∈ coins, coin.isSpendable = true := by
  intro coins tx hmem hcb coin hcoin
  obtain ⟨found, hfound, hscripts⟩ := h.scripts
  rw [hcoins, Option.mem_def, Option.some.injEq] at hfound
  subst hfound
  obtain ⟨-, hpass⟩ := (Script.connectBlockScriptsRule_holds_iff _ _ _ _).mp hscripts
  obtain ⟨-, haligned⟩ := spentCoinsAligned_of_blockSpentCoinsCore? hcoins
  have hlen : coins.length = tx.body.inputs.val.length := by
    have hswap : (tx, coins) ∈ b.txs.val.zip spentCoins := by
      rw [← List.zip_swap]
      exact List.mem_map_of_mem (f := Prod.swap) hmem
    exact haligned (tx, coins) hswap hcb
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hcoin
  have hcheck := hpass coins tx hmem hcb i (hlen ▸ hi)
  cases hs : coin.isSpendable with
  | true => rfl
  | false =>
    have hbad : coin.output.scriptPubKey.isUnspendable = true := by
      simpa [Coin.isSpendable] using hs
    rw [Script.scriptCheck_of_isUnspendable _ (by rw [List.getElem?_eq_getElem hi, hget]) hbad]
      at hcheck
    exact absurd hcheck Bool.false_ne_true

/-- A block that connects satisfies the premises of the supply bound under
Core's fold at the state's height: Core's coin lists exist, only the first transaction is
coinbase-shaped, every transaction's spent outpoints are distinct, every
other transaction's coins cover its outputs, and the coinbase amount rule
holds. -/
theorem BlockConnects.supplyPremises {pow : PowParams} {params : ChainParams} {s : ChainState}
    {b : Block} (h : BlockConnects pow params s b) :
    BlockSupplyPremisesCore params s.height s.utxos b := by
  obtain ⟨spentCoins, hmem, hamount⟩ := h.coinbaseAmount
  have hcoins : s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins := hmem
  have hstateless := (Block.statelessChecks_iff _ _ _).mp
    ((blockStatelessRule_check_iff _ _ _).mp (((blockStatelessRule _).check_iff _).mpr h.stateless))
  obtain ⟨-, -, ⟨coinbase, rest, htxs, hcb, hrest⟩, -⟩ := hstateless
  refine ⟨spentCoins, hcoins, ?_, ?_, ?_, hamount⟩
  · rw [htxs]
    exact fun tx htx => Tx.not_coinbase_of_wellFormed (hrest tx htx)
  · intro tx htx
    rw [htxs] at htx
    rcases List.mem_cons.mp htx with rfl | htx
    · have hshape := hcb.coinbase
      unfold Tx.Coinbase at hshape
      unfold TxBody.spends
      split at hshape
      · rename_i input hinputs
        simp [hinputs]
      · exact hshape.elim
    · exact (hrest tx htx).allInputOutpointsDistinct
  · exact BlockInputsValidCore.valueOut_le h.inputs hcoins

/-- The total value of the coin set after a block that connects is at most
the total before it plus the subsidy at the state's height. -/
theorem BlockConnects.totalValue_successor_le {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b) :
    (s.successor b).utxos.totalValue
      ≤ s.utxos.totalValue + blockSubsidy params.subsidyHalvingInterval s.height :=
  UtxoSet.totalValue_applyTxsCore_le_of_supplyPremisesCore h.supplyPremises

/-- Every transaction of a block that connects has at most `2 ^ 32` outputs:
the stateless conjunct bounds each transaction's stripped size by the block
weight limit (`CheckTransaction`, `tx_check.cpp:18-21`), and each output
takes at least one byte of it. -/
theorem BlockConnects.outputs_length_le {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b) :
    ∀ tx ∈ b.txs.val, tx.body.outputs.val.length ≤ 2 ^ 32 := by
  have hstateless := (Block.statelessChecks_iff _ _ _).mp
    ((blockStatelessRule_check_iff _ _ _).mp (((blockStatelessRule _).check_iff _).mpr h.stateless))
  obtain ⟨-, -, ⟨coinbase, rest, htxs, hcb, hrest⟩, -⟩ := hstateless
  intro tx htx
  rw [htxs] at htx
  rcases List.mem_cons.mp htx with rfl | htx
  · exact Tx.outputs_length_le_of_strippedSize hcb.strippedSizeLeMaxStrippedTransactionSize
  · exact (hrest tx htx).outputs_length_le

/-- In a block that connects onto a state whose coin set holds only
spendable coins, when every transaction creates no outpoint the tree's
running set holds after its spends, the tree's computation
`UtxoSet.blockSpentCoins?` gives the same coin lists as Core's running view,
which the rules read. -/
theorem BlockConnects.blockSpentCoins?_eq_core {pow : PowParams} {params : ChainParams}
    {s : ChainState} {b : Block} (h : BlockConnects pow params s b)
    (hspendable : UtxoSet.FilteredOf s.utxos s.utxos)
    (hfresh : ∀ i (hi : i < b.txs.val.length),
      ∀ o ∈ b.txs.val[i].body.creates.map Prod.fst,
        o ∉ (s.utxos.applyTxs s.height (b.txs.val.take i)).spend b.txs.val[i].body.spends) :
    ∃ spentCoins, s.utxos.blockSpentCoinsCore? s.height b.txs.val = some spentCoins ∧
      s.utxos.blockSpentCoins? s.height b.txs.val = some spentCoins := by
  obtain ⟨spentCoins, hcoins, -⟩ := h.scripts
  exact ⟨spentCoins, hcoins, hspendable.blockSpentCoins?_of_core
    (fun i hi => ⟨h.outputs_length_le _ (List.getElem_mem hi), hfresh i hi⟩) hcoins⟩

end BtcLean.Consensus
