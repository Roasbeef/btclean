# BtcLean/Consensus

The rules layer: the central, legible statement of what Bitcoin consensus
demands, stated over the `Chainstate/` machine and never inside it (rules
import the machine; the machine never imports rules). The root consensus
judgment is whether a candidate block extends a parent-chain state under the
active ruleset, not whether a transaction is valid in isolation. Rules
therefore separate along two axes — their scope (transaction-local premises
vs block-wide conditions) and what they need (nothing beyond the object vs
chain state and position). This directory supplies the reusable transaction
premises, the block-wide rules, and their composition into extension
validity: `BlockConnects` in [`ConnectBlock.lean`](#connecting-a-block)
connects a block onto a chain state, and `ValidChain` in `ValidChain.lean`
folds it over a chain from genesis.

Three disciplines hold everywhere. First, this is an abstract reasoning model:
its rules are factored to make protocol behavior and Bitcoin-level theorems
legible, not to reproduce Core's C++ control flow definitionally. Core strongly
influences the initial boundaries, and every claim about its behavior carries a
release-pinned source citation. Implementation-shaped transcriptions belong in
`Impl/`, where they can be proved equivalent to this model at the observable
boundary — accepted block extensions and the state transitions they produce —
and other implementations or forks can be compared against the same object.
Second, no premise embeds an activation height: premises take evaluation
context (the admitting block's height, block time, and median-time-past) plus
an explicit lock-time-clock choice. The activation leaves assemble applicability
outside those premises; the height-indexed ruleset is `ChainParams` with
`ScriptFlagParams`, which `BlockConnects` (`ConnectBlock.lean`) reads.
Third, enforced premises have named `Prop`
specifications and executable decisions. An optimized `Bool` checker carries a
proved equivalence to its specification; derived properties (conservation, the supply
limit) are theorems only, never runtime checks.

## The shape of a rule

`Rule.lean` packages an independently stated requirement with its checker and
an equivalence proof. `Rule.when` composes applicability with enforcement.
The [activation leaves](Activation/README.md) use that boundary to select
requirements, starting with established activation heights. Existing named
transaction predicates remain available to downstream proofs.

For a fixed input type, rules form a partial order: `stronger ≤ weaker` means
that satisfying the stronger requirement implies the weaker one. Conjunction
is meet (`⊓`); top (`⊤`) accepts every input. The
[composition leaves](Rule/README.md) use these standard mathlib structures for
finite bundles and context projection.

`Rule.ext` identifies rules whose requirements are pointwise equivalent:
`check_iff` then determines the same Boolean result for every input. This is
extensional equality of rules and checkers; it does not assert equal runtime
cost or evaluation order.

Downstream code needing categorical language can import
`Mathlib.CategoryTheory.Category.Preorder` to obtain the standard thin category
from this order. The rule layer needs no separate category hierarchy or
category import.

Checked claims:

- `Rule.ofDecidable`: the packaged checker decides the supplied predicate.
- `Rule.when`: conditional enforcement retains checker/specification agreement.
- `Rule.ext`: equivalent requirements determine equal checked rules.
- `instPartialOrderRule`, `instSemilatticeInfRule`, and `instOrderTopRule`:
  implication, conjunction, and universal acceptance satisfy the standard
  order laws.
- `Rule.check_inf` and `Rule.check_top`: meet uses Boolean conjunction and
  top's checker always accepts.

Why it matters: applicability can change without changing a requirement's
statement, while standard algebraic laws compose the rules and their proofs.

## Existing transaction requirements

`Limits.lean` holds the numeric constants (`maxMoney`, `coinbaseMaturity`,
`maxStrippedTransactionSize`, `maxBlockWeight`, `witnessScaleFactor`, `maxBlockSigOpsCost`,
`lockTimeThreshold`,
`sequenceFinal`, `minCoinbaseScriptSigSize`, `maxCoinbaseScriptSigSize`), each citing
its Core counterpart. `LockTime.lean` interprets
the raw transaction lock-time field as disabled, an absolute block height, or
an absolute time; BIP68 relative locks are the separate sequence-field leaf
`SequenceLocks.lean`. `TxContext.lean` carries the admitting height plus separately named block
time and median-time-past values. `LockTimeClock` (`LockTimeClock.lean`)
selects which one measures
absolute time locks: BIP113 changed that choice without changing `IsFinalTx`
([Bitcoin Core v28.0, `validation.cpp` lines
4224–4238](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4224-L4238)),
so the block rule `blockFinalityRule` (`BlockFinality.lean`) makes the clock
choice by height. `ScriptCheck.lean` is the script-validity parameter: these
premises take an abstract judgment over (all spent coins, input index,
spending transaction) — wide in the coin list because taproot signature
hashes commit to every spent output — with widening combinators (`ofCoinFree`,
`ofPerInput`) so narrower judgments are stated at their natural scope. The
formal script model in [`Script/`](../Script/README.md) supplies Core's
judgment, `scriptCheck`, which the block rule uses. The indexed interface is
backed by a pointwise alignment theorem.

## Transaction-local premises

`TxStateless.lean`: what a non-coinbase transaction must satisfy before any chain
state is consulted — Core's [`CheckTransaction`, Bitcoin Core v28.0,
`tx_check.cpp` lines
11–59](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_check.cpp#L11-L59).
Empty inputs are an explicit premise: the syntax now admits the degenerate
empty-input/output object Core's witness-aware decoder accepts
([`transaction.h` lines
220–252](https://github.com/bitcoin/bitcoin/blob/v28.0/src/primitives/transaction.h#L220-L252)).
Negative amounts remain unrepresentable, and in `Nat` one total-value bound
subsumes Core's per-output and running-total `MoneyRange` checks. The
one-million-byte stripped-size ceiling is also a transaction-local
rule. Current Core expresses the equivalent predicate in block-weight units;
`Tx.strippedSize_bound_iff_core` records that implementation correspondence
without making the semantic rule depend on SegWit constants. Coinbase placement
is a block rule (`blockStatelessRule`, `BlockCheck.lean`); its
transaction-local premises are specified below.

The six reusable predicates name the logical premises independently of their
Boolean evaluation:

- `Tx.InputsNonempty` and `Tx.OutputsNonempty`: nonempty input and output lists.
- `Tx.AllInputOutpointsDistinct`: no repeated outpoint within one transaction.
- `Tx.AllInputOutpointsNeNull`: every input outpoint differs from `OutPoint.null`.
- `Tx.TotalOutputValueLeMaxMoney`: summed output value ≤ `Consensus.maxMoney`.
- `Tx.StrippedSizeLeMaxStrippedTransactionSize`: witness-stripped bytes ≤
  `Consensus.maxStrippedTransactionSize`.

`Tx.WellFormed` collects these propositions, and `Tx.isWellFormed` decides them.
Each proof field mirrors its predicate's name with a lowercase initial:
`inputsNonempty : tx.InputsNonempty`, for example.
Nonemptiness concerns the transaction's own lists, not the availability of
referenced outputs in a UTXO set. Distinctness is transaction-local, and both numeric
bounds include equality. The kernel reuses this vocabulary and proves its packed
size measurement leaves the checker unchanged.

Checked claims:

- `Tx.strippedSize_bound_iff_core`: the semantic stripped transaction-size
  bound is exactly equivalent to Core v28's weight-unit expression.
- `Tx.isWellFormed_iff`: the stateless checker accepts a transaction exactly
  when some input and output exist, no outpoint is spent twice, no input claims
  the null outpoint, the outputs create at most `maxMoney` satoshis, and the
  stripped serialization fits within the one-million-byte ceiling.
- `Tx.outputs_length_le_of_strippedSize`, `Tx.WellFormed.outputs_length_le`:
  that stripped-size rule implies every accepted transaction, coinbase
  included, has at most `2 ^ 32` outputs, so its `UInt32` output indices
  cannot wrap.
- `Tx.inputs_length_lt_of_strippedSize`, `Tx.WellFormed.inputs_length_lt`,
  `Tx.toNat_ofNat_inputIndex_of_strippedSize` and
  `Tx.WellFormed.toNat_ofNat_inputIndex`: the same rule gives fewer than
  `2 ^ 32` inputs, so `UInt32.ofNat` of an input index is the index.
Why it matters: these are reusable premises a block validator establishes for
every transaction before it ever reads the UTXO set, and the null-outpoint
rule excludes coinbase-shaped transactions from the non-coinbase judgment.

## Coinbase transaction-local premises

`CoinbaseStateless.lean` separates classification from well-formedness.
`Tx.Coinbase` means exactly one null-prevout input, following Core's
[`IsCoinBase`](https://github.com/bitcoin/bitcoin/blob/fc6923cec5b440b611700f6629d8c6a61c6f11bd/src/primitives/transaction.h#L341-L344).
A malformed coinbase still satisfies that classification.

`Tx.CoinbaseWellFormed` collects the classification, `OutputsNonempty`,
`TotalOutputValueLeMaxMoney`, `StrippedSizeLeMaxStrippedTransactionSize`, and:

- `AllScriptSigSizesGeMinCoinbaseScriptSigSize`: every input scriptSig has at
  least `Consensus.minCoinbaseScriptSigSize` bytes (2).
- `AllScriptSigSizesLeMaxCoinbaseScriptSigSize`: every input scriptSig has at
  most `Consensus.maxCoinbaseScriptSigSize` bytes (100).

Both bounds are inclusive. The single-input classification makes these bounds
apply to the coinbase's sole scriptSig and already ensures nonempty, distinct
inputs. Proof fields mirror the predicates' names, as in `Tx.WellFormed`.

Checked claims:

- `Tx.coinbaseWellFormed_iff`: the specification record holds exactly when
  its six named premises hold; these premises supply its decision procedure.

Why it matters: coinbase transaction-local semantics now live in the main
specification. The [kernel](../../Kernel/README.md) proves its packed checker
decides these premises. Block position, height commitments, subsidy, and fees
are outside this judgment; the block rules composed in `BlockConnects`
(`ConnectBlock.lean`) check them. It does not establish full validity.

## The `CheckTxInputs` premises

`InputsValid.lean` states the five premises of Core's
[`Consensus::CheckTxInputs`, Bitcoin Core v28.0, `tx_verify.cpp` lines
164–204](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L204)
once, as `Tx.InputsValid`: inputs present (`missingorspent`), spent coinbase
coins mature, input value and fee within `maxMoney`, and inputs covering
outputs. The block rule `BlockConnects` reads them through
`BlockInputsValidCore`, and the transaction premise `Tx.Admissible`
(below) extends them.

Checked claims:

- `Coin.isMature_iff`: the maturity checker accepts a coin at a height
  exactly when it is non-coinbase or at least `coinbaseMaturity` blocks
  deep.
- `Tx.checkInputs_iff`: the checker accepts exactly when the five premises
  hold.

Why it matters: the block rule and the transaction premise state the same
five checks with one definition, so a fact proved about one is a fact
about the other.

## Contextual transaction premises

`TxContextual.lean`: what a non-coinbase transaction must satisfy relative to the
UTXO set and the admitting block — Core's [`Consensus::CheckTxInputs`, Bitcoin
Core v28.0, `tx_verify.cpp` lines
164–204](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L204)
and [`IsFinalTx`, lines
17–37](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L17-L37),
script validity as the parameter, plus
`creates_do_not_overwrite`: no created outpoint may currently hold an unspent
coin. Input value and fee retain Core's explicit `MoneyRange` checks over
arbitrary UTXO sets ([Bitcoin Core v28.0, `tx_verify.cpp` lines
184–200](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L184-L200));
the supply bound on reachable states now exists
(`ValidChain.totalValue_mainnet_lt_maxMoney`, and
`ValidChain.totalValue_lt_maxMoney` for any halving interval up to
210,000), and on the running views of a valid chain the block-level form of
these checks is implied by the other premises
(`ValidChain.inputsValid_iff`, see "The `MoneyRange` checks on inputs and
fees on a reachable state" below). The no-overwrite rule is BIP30's content in current-state
vocabulary — recreating a fully-spent outpoint stays legal; the two 2010
duplicate-coinbase blocks and Core's post-BIP34 skip of the scan are activation
history ([Bitcoin Core v28.0, `validation.cpp` lines
2495–2575](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2495-L2575))
(the block rule `bip30Rule`, `Bip30.lean`), not rule content. BIP68 relative
lock times are checked by the block rule `sequenceLocksRule`
(`SequenceLocks.lean`), not here ([Bitcoin Core v28.0,
`tx_verify.cpp` lines
39–109](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L39-L109)).

`Tx.Admissible` extends `Tx.InputsValid` (`InputsValid.lean`, above) with
the no-overwrite and script fields. Its former absolute lock-time field,
for non-coinbase transactions under a caller-chosen clock, was retired:
Core's check is the block rule `blockFinalityRule` (`BlockFinality.lean`),
and the clock parameter went with it. The no-overwrite field stays beside
the block rule `bip30Rule`, because it is the freshness hypothesis of the
exact accounting identity `UtxoSet.totalValue_apply_of_admissible`, which
needs freshness against the running set at every height; `bip30Rule` reads
the set before the block and is skipped between the BIP34 hash and
`BIP34_IMPLIES_BIP30_LIMIT`.

Checked claims:

- `TxBody.isLockTimeSatisfied_iff`: the absolute lock-time checker accepts
  exactly when the lock is disabled, already past on its selected axis, or
  overridden by every input carrying `sequenceFinal`.
- `Tx.spentCoins_aligned`: under the existence premise, each spent coin is
  exactly the lookup of the outpoint named by the corresponding input.
- `Tx.spentCoins_length`: the aligned input and coin lists have equal length.
- `Tx.isAdmissible_iff`: the contextual checker accepts exactly when inputs
  exist, coinbase spends are mature, cumulative input value and fee remain
  within `maxMoney`, inputs cover outputs, no created outpoint is currently
  unspent, and every input passes the script judgment.

Why it matters: the specification record's fields are, by construction, the
hypotheses of the machine's action theorems. They are the contextual premises
the block fold consumes, stated in exactly the vocabulary the ledger
accounting uses.

## Guarded non-coinbase transaction step

`ApplyChecked.lean`: where transaction premises meet the machine. The
discharge lemma converts an admissible transaction's guarantees into the
action theorems'
hypotheses, the gated conservation theorems specialize the accounting
identity with every local machine obligation discharged, and `applyChecked`
is an internal non-coinbase transaction step. The composed block rule
`BlockConnects` does not iterate it; `blockInputsValid_of_foldlM_applyChecked`
relates a fold of it to the block's input checks. It is not a root consensus
interface: only `BlockConnects` establishes a valid extension. Conservation
is the accounting identity, and "the total drops by exactly the fee" is its
English reading; the fee as a value is `txFee` in `BlockReward.lean`.

Checked claims:

- `Tx.creates_do_not_overwrite_after_spend`: an admissible transaction's
  created outpoints remain fresh after its spends are erased.
- `UtxoSet.totalValue_apply_of_admissible`: for a premise-passing transaction,
  total value after plus value spent equals total value before plus value
  created.
- `UtxoSet.totalValue_apply_le_of_admissible`: a premise-passing transaction
  never increases the total value the set holds.
- `UtxoSet.applyChecked_eq_some_iff`: the internal step succeeds exactly when
  its transaction premises hold and then agrees with the guard-free action.

Why it matters: these are the per-transaction accounting facts. The block
version of the delta invariant — a block grows the total by at most the
subsidy — and the 21-million supply bound over valid chains are proved in
`BlockReward.lean`, `BlockCoreView.lean` and `ValidChain.lean`.

## Block signature-operation limit

`BlockSigOps.lean` states Core's two `bad-blk-sigops` checks as block-wide
conditions: `legacySigOpCountRule`, the context-free `CheckBlock` bound
(summed legacy count times `witnessScaleFactor` at most
`maxBlockSigOpsCost`, [Bitcoin Core v28.0, `validation.cpp` lines
4049–4056](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4049-L4056)),
and `BlockSigOpCostWithinLimit`, the `ConnectBlock` bound on the summed
transaction costs ([lines
2649–2657](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2649-L2657)).
The sum pairs coin lists with transactions by `List.zipWith`; the rule
`BlockConnects` carries is `connectBlockSigOpCostRule`
(`BlockSigOpsConnect.lean`, below), which adds one coin list per
transaction.
As with `ScriptCheck`, the per-transaction measure is a parameter
(`SigOpCost`); the [script layer](../Script/README.md#signature-operation-counting)
supplies Core's. Each transaction's spent coins are an input, since inside a
block they include outputs created earlier in the same block.
`BlockConnects` (`ConnectBlock.lean`) is the integration point: it determines
those coins (`UtxoSet.blockSpentCoinsCore?`) and conjoins the connect-time
rule with the others.

Checked claims:

- `runningSigOpCostWithinLimit_iff` and
  `blockSigOpCostWithinLimit_iff_running`: Core checks the running sum after
  every transaction; that running check passes exactly when the final sum
  is within the limit.
- `not_blockSigOpCostWithinLimit_of_lt` and
  `legacySigOpCountRule_check_eq_false`: a summed cost, or summed legacy
  count times 4, above 80,000 is not within the limit.

Why it matters: the limit is a block-validity condition no transaction
premise implies; stating it as a `Rule` lets the block fold carry it with
the same order and conjunction laws as every other requirement.

## Block script rule

`BlockScripts.lean` states the script loop of Core's `ConnectBlock` as a
block-wide `Rule` ([Bitcoin Core v28.0, `validation.cpp` lines
2659–2664](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2659-L2664)):
every transaction that is not a coinbase has all its inputs checked against
the coins it spends. As with `BlockSigOps.lean`, the judgment is a
parameter (`ScriptCheck`), and the coins each transaction spends are an
input, a list parallel to the transactions, not computed from a UTXO set.
The rule pairs the two lists with `List.Forall₂`, so a coin list per
transaction is part of the requirement.
The [script layer](../Script/README.md#the-script-rule-of-a-block) supplies
`scriptCheck` and the block's flags.

Checked claims:

- `inputScriptsCheck_iff`: the Bool checker over input indices accepts
  exactly when every input passes the judgment.
- `blockScriptsRule_holds_iff`: the rule holds exactly when there is one coin
  list per transaction and every input of every non-coinbase transaction
  passes the judgment with that transaction's coin list.

Why it matters: the block rule `BlockConnects` needs the script requirement as a
`Rule` it can carry with the order and conjunction laws of the others; this
fixes its form and the pairing of transactions with coin lists.

## The coins each transaction of a block spends

`BlockSpentCoins.lean` computes the coin lists the block script rule takes,
from the UTXO set before the block. `UtxoSet.blockSpentCoins? utxos height
txs` threads the set through the transactions in order with the
`Chainstate/` action `UtxoSet.apply`, as `ConnectBlock` calls `UpdateCoins`
after each transaction ([Bitcoin Core v28.0, `validation.cpp` lines
2618–2679](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2618-L2679)),
so a transaction may spend an output created earlier in the same block. A
coinbase-shaped transaction spends nothing and gets an empty list. Every
other transaction gets `Tx.spentCoins?`, the lookup of its inputs in the
current set, which returns `none` when an outpoint is missing; one missing
outpoint makes the whole computation `none`, so no input is dropped (the
existing `Tx.spentCoins` drops missing coins with `filterMap`). Created
coins are stamped with the block's height and the creating transaction's
coinbase shape, as Core's `AddCoins` does. This is not the block fold: it
checks nothing but the presence of the spent coins.

Checked claims:

- `Tx.spentCoins?_eq_some_iff`: the lookup succeeds with a coin list exactly
  when the list has one coin per input and each coin is the set's entry at
  the input's outpoint.
- `Tx.spentCoins?_eq_none_iff`: the lookup fails exactly when some input
  names an outpoint that is not in the set.
- `UtxoSet.blockSpentCoins?_eq_some_iff`: the computation succeeds with a
  list exactly when there is one coin list per transaction and list `i` is
  `Tx.inputCoins?` of transaction `i` in the set after applying the first
  `i` transactions: empty for a coinbase-shaped transaction, otherwise the
  lookup of its inputs.
- `UtxoSet.blockSpentCoins?_eq_none_iff`: the computation fails exactly when
  some transaction `i` that is not coinbase-shaped has an input whose
  outpoint is missing from the set after applying the first `i`
  transactions.

Why it matters: the coin lists of a block can be computed from a UTXO set
instead of supplied from outside. The composed rule `BlockConnects` reads
the lists of the same computation over Core's action,
`UtxoSet.blockSpentCoinsCore?` (`BlockCoreView.lean`); the tree's
computation here remains the one the supply bound over the tree's fold
(`BlockReward.lean`) is stated over.

## Chain parameters

`ChainParams.lean` collects the consensus parameters block acceptance reads
that no other module owns, with Bitcoin Core v28.0's mainnet values
([`kernel/chainparams.cpp` lines
87–138](https://github.com/bitcoin/bitcoin/blob/v28.0/src/kernel/chainparams.cpp#L87-L138)):
the genesis block, the subsidy halving interval (210,000), the BIP34 height
(227,931) and hash, the two blocks `IsBIP30Repeat` exempts (91,842 and
91,880, [`validation.cpp` lines
6304–6308](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L6304-L6308)),
`BIP34_IMPLIES_BIP30_LIMIT` (1,983,702, [`validation.cpp` line
2533](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2533)),
and the existing `ScriptFlagParams` as one field, so the script deployment
heights are stated once. Proof-of-work parameters are not part of it. The
genesis block is built field by field from the arguments Core passes to
`CreateGenesisBlock`; `Tests/ChainParams.lean` checks that it encodes to the
genesis bytes in `Tests/GoldenVectors.lean`.

Checked claims:

- `ChainParams.mainnetGenesis_hash`: the genesis header hashes to Core's
  asserted `hashGenesisBlock`, checked by the kernel.
- `ChainParams.mainnetGenesis_merkleRoot`: the genesis merkle root field is
  the txid of the genesis coinbase, checked by the kernel.

Why it matters: the composed block rule takes its heights, its genesis state
and its BIP30 exceptions from one record, and the genesis block it starts
from is tied by proof to the hash every node agrees on.

## Other networks and version bits

`Networks/` holds Bitcoin Core v28.0's testnet3, testnet4, default signet and
regtest parameters as `PowParams`, `ScriptFlagParams`, `ChainParams` and
`HeaderChainParams` instances, each value cited to its line of
[`kernel/chainparams.cpp`](https://github.com/bitcoin/bitcoin/blob/v28.0/src/kernel/chainparams.cpp),
each genesis block built from its `CreateGenesisBlock` arguments and its
hash checked by the kernel against Core's asserted `hashGenesisBlock`. The
testnet minimum-difficulty rule, `fPowNoRetargeting` and the BIP94 retarget
base were already parameters of `getNextWorkRequired`, so those networks'
header rules need nothing new. The BIP94 timewarp check, the one header
check that was missing, is a conjunct of `HeaderChainParams.headerRule`, so
`ValidHeaderChain` and `BlockConnects` contain it; it accepts every header
when `enforce_BIP94` is clear, so no mainnet statement changed. The earlier
form that composed it beside the header rule (`headerRuleBip94`,
`ValidHeaderChainBip94`) is kept and proved equal to the main definitions.
Signet's block-solution check (`CheckSignetBlockSolution`) is
`signetSolutionRule` in `SignetSolution.lean`, a conjunct of `BlockConnects`
that reads the optional challenge `ChainParams.signetChallenge`: `none` on
every network but signet, where the conjunct holds for every block.
`VersionBits/` transcribes BIP9's `GetStateFor` and the
per-network Taproot and test-dummy deployments; no v28.0 consensus rule reads
them, so the script flags of every network are `GetBlockScriptFlags` from
heights and exceptions alone. Details are in
[`Networks/README.md`](Networks/README.md) and
[`VersionBits/README.md`](VersionBits/README.md).

Checked claims:

- `ChainParams.testnet3Genesis_hash`, `ChainParams.testnet4Genesis_hash`,
  `ChainParams.signetGenesis_hash`, `ChainParams.regtestGenesis_hash`: each
  genesis header hashes to Core's asserted hash.
- `HeaderChainParams.headerRule_holds_iff_of_not_bip94`: without BIP94, as
  on mainnet, the header rule's timewarp conjunct is trivially true.
- `HeaderChainParams.headerRuleBip94_holds_iff`, `validHeaderChainBip94_iff`:
  the earlier forms equal the header rule and `ValidHeaderChain`.
- `ThresholdChecker.stateFor_drop_of_le_mod`,
  `ThresholdChecker.stateForPeriod_active_of_le`: a BIP9 state changes only
  at a period boundary, and `active` is terminal on a chain satisfying
  `time-too-old`.

Why it matters: the rules of the tree were stated with network parameters
from the start; with the other networks' values in place, a header chain
or a block chain on testnet4 or signet is the same predicate with different
numbers, and the one rule that differs in kind, signet's signature, is
part of the same block rule.

## The signet block solution

`SignetSolution.lean` transcribes Bitcoin Core v28.0's
`CheckSignetBlockSolution`
([`signet.cpp` lines 68–151](https://github.com/bitcoin/bitcoin/blob/v28.0/src/signet.cpp#L68-L151)),
which `CheckBlock` runs on a signet and rejects with `bad-signet-blksig`.
The genesis block passes. Otherwise the coinbase's witness commitment
output (the last one, as `GetWitnessCommitmentIndex` finds it) is
tokenized and written back as `FetchAndClearCommitmentSection` does: the
first push longer than four bytes that opens with `ecc7daa2` gives the
solution and keeps only those four bytes, nonempty pushes are re-encoded
minimally, other tokens keep only their opcode byte, and tokenizing stops
at a truncated push. The solution parses as a scriptSig and a witness
stack with nothing after them. A merkle root is recomputed with the
rewritten coinbase; `to_spend` pushes the block's version, previous hash,
that root and time and pays to the challenge; `to_sign` spends it with the
solution; and `verifyScript` runs under P2SH, WITNESS, DERSIG and
NULLDUMMY. `signetSolutionRule params` applies the check when
`params.signetChallenge` is `some`, and holds for every block when it is
`none`, which it is on every network but signet.

Checked claims:

- `signetSolutionRule_holds_of_none`, `mainnet_signetSolutionRule_holds`:
  without a challenge, in particular on mainnet, the rule accepts every
  block.
- `signetSolutionRule_holds_iff`: with a challenge, the rule is
  `checkSignetBlockSolution` under it and the network's genesis hash.
- `checkSignetBlockSolution_of_hash_eq_genesis`: the genesis block passes.

`Tests/SignetBlocks.lean` runs the rule under `lake test` on real signet
blocks 2,016 and 199,999 (42 transactions): both pass; a changed time or
previous hash, a flipped solution byte, a removed solution and a dropped
transaction fail; a changed nonce passes, since the solution does not sign
it.

Why it matters: `BlockConnects` on the signet parameters is Core's block
rule on signet, so a signet chain is the same predicate as a mainnet chain
with one more conjunct, and that conjunct costs nothing on mainnet.

## Fork choice

`ForkChoice.lean` states the consensus part of Core's chain selection
([`node/blockstorage.cpp` lines
155–172](https://github.com/bitcoin/bitcoin/blob/v28.0/src/node/blockstorage.cpp#L155-L172),
[`validation.cpp` lines
3240–3298](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L3240-L3298)):
`Preferred work valid candidates chain` holds when the chain is a valid
candidate and no valid candidate has more work. It is parametric in the
chain type, the work function and the validity predicate.
`HeaderChain/ForkChoice.lean` instantiates it with header chains, and
`PreferredBlockChain` in `ValidChain.lean` with block chains under full block
validity. Core's tie breaks
(`nSequenceId`, the order blocks were received, then pointer order) are
local, as are `nMinimumChainWork`, `assumevalid`, checkpoints,
`invalidateblock` and `preciousblock`.

Checked claims:

- `Preferred.work_eq`: two preferred chains have equal work.
- `preferred_union_iff`: adding candidates with no valid chain of more work
  leaves preference unchanged.
- `not_preferred_of_lt`: a valid candidate with more work makes a chain not
  preferred.
- `exists_preferred`: a finite candidate set with a valid chain has a
  preferred chain.
- `isPreferred_iff`: the checker decides preference over a candidate list.
- `PreferredWithTieBreak.preferred`, `PreferredWithTieBreak.unique`,
  `exists_preferredWithTieBreak`: with a tie-break order `before` supplied by
  the node, `PreferredWithTieBreak` refines `Preferred` (a chain preferred
  with the tie break is preferred), picks at most one chain when `before` is
  asymmetric, and picks one from any finite candidate set with a valid chain
  when `before` is a strict total order.
- `preferred_iff_of_work_eq`, `preferredWithTieBreak_iff_of_work_eq`: two
  work functions that agree on every valid candidate pick the same chains,
  with or without a tie break; this is how Core's wrapped 256-bit
  `nChainWork` is related to the unbounded work.

Decision (ties): `Preferred` stays work-only, and the tie break is a
parameter beside it rather than part of it. The part of
`CBlockIndexWorkComparator` that is transcribed is its shape: compare work
first, and only on equal work consult an order on the entries. The order
itself is node-local and outside: the `nSequenceId` a node assigns as block
data arrives (zero for blocks loaded from disk), the pointer addresses that
break the remaining ties, and `preciousblock`, which rewrites a sequence id
on request. Two nodes with the same candidates can follow different
equal-work chains, and no consensus statement depends on which.

Why it matters: the chain a node follows is fixed by consensus only up to
equal work, and these theorems are stated so that they hold for whichever
validity predicate the block layer supplies.

## Coinbase height commitment (BIP34)

`CoinbaseHeight.lean` states Core's `bad-cb-height` check as a `Rule` over a
height and a block ([Bitcoin Core v28.0, `validation.cpp` lines
4242–4249](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4242-L4249)):
from `bip34Height` (227,931 on mainnet) the first scriptSig of the block must
begin with `CScript() << nHeight`. `pushInt64` transcribes
`CScript::push_int64` ([`script.h` lines
416–431](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/script.h#L416-L431)):
`OP_1NEGATE` and `OP_1`–`OP_16` for −1 and 1–16, `OP_0` for 0, and otherwise
a push of the minimal Script number (`ScriptNum.encode`, `pushEncoding`). A
block with no first input has an empty first scriptSig, so the rule rejects
it once active; Core never reaches this check for such a block, because
`CheckBlock` rejects it first.

Checked claims:

- `pushInt64Value_pushInt64`: a left inverse recovers every integer of
  magnitude below 2^31 from its push.
- `coinbaseHeightPrefix_injective`, `eq_of_coinbaseHeightPrefix_prefix`: for
  heights below 2^31 (Core's `nHeight` is an `int`), the prefix determines
  the height, and a byte string begins with the prefix of at most one height.
- `pushInt64_eq_cons`: below 2^31 the push is an opcode followed by exactly
  its direct-push length of bytes.
- `pushInt64_length_le_of_lt`, `pushInt64_length_le`,
  `coinbaseHeightPrefix_length_le`: an `int64_t` other than the least pushes
  in at most 9 bytes, and a height below 2^31 in at most 5.
- `coinbaseHeightPrefix_ne_nil`: the prefix is never empty.
- `coinbaseHeightRule_holds_of_lt`, `coinbaseHeightRule_holds_iff`: below the
  BIP34 height every block passes; from it, a block passes exactly when its
  first scriptSig begins with the prefix.

Tests: `Tests/CoinbaseHeight.lean` compares the prefix with a separate
Python transcription at 15 heights, and runs the rule on the coinbase of
mainnet block 481,824 (scriptSig `03 20 5a 07 …`). The coinbases of 227,930
and 227,931 are not in the tree; the activation boundary is tested on
hand-built blocks.

Why it matters: from BIP34 on, two coinbases at different heights below 2^31
cannot have the same scriptSig, so they cannot have the same txid unless
double SHA-256 collides. That is the property behind Core skipping the
BIP30 check from the BIP34 height up to 1,983,702; the upper limit exists
because some blocks before BIP34 have scriptSigs that begin with the prefix
of a later height ([`validation.cpp` lines
2507–2533](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2507-L2533)).

## Block subsidy

`BlockSubsidy.lean` transcribes `GetBlockSubsidy` ([Bitcoin Core v28.0,
`validation.cpp` lines
1919–1930](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L1919-L1930)):
`50 * COIN` shifted right by `height / interval`, and zero from 64 halvings
on. The `bad-cb-amount` rule that compares the coinbase's outputs with the
subsidy plus fees is not stated here, since the fee sum needs the coins the
block spends.

Checked claims:

- `blockSubsidy_of_lt`: below 64 halvings the subsidy is `50 * coin` divided
  by two to the number of halvings.
- `blockSubsidy_antitone`, `blockSubsidy_le_initial`: the subsidy never
  increases with height and is at most 50 bitcoin.
- `blockSubsidy_eq_zero_of_le`: for a positive interval the subsidy is zero
  from height `64 * interval`.
- `blockSubsidy_mainnet_eq_zero_iff`: on mainnet the subsidy is zero exactly
  from height 6,930,000, after 33 halvings, since 50 bitcoin is below 2^33
  satoshis.
- `sum_blockSubsidy_mainnet`, `sum_blockSubsidy_mainnet_lt_maxMoney`: the
  mainnet subsidies of all heights sum to 2,099,999,997,690,000 satoshis,
  below `maxMoney`.
- `periodSubsidySum_eq`, `sum_blockSubsidy_le`: the subsidies at the start
  of the 64 halving periods sum to 9,999,999,989 satoshis, and for a
  positive halving interval the subsidies of any prefix of heights sum to
  at most the interval times that number.
- `ChainParams.subsidyBelowMaxMoney_iff`: the decidable predicate
  `ChainParams.SubsidyBelowMaxMoney`, a positive interval whose total
  subsidy is below `maxMoney`, holds exactly for the intervals 1 to
  210,000.
- `sum_blockSubsidy_lt_maxMoney`, `ChainParams.mainnet_subsidyBelowMaxMoney`:
  under the predicate every prefix sum of the subsidies is below
  `maxMoney`, and mainnet satisfies it.

Tests: `Tests/BlockSubsidy.lean` transcribes Core's `block_subsidy_test` and
`subsidy_limit_test` (`src/test/validation_tests.cpp` lines 24–67) and checks
the mainnet subsidy around the first four halvings.

Why it matters: the coinbase amount rule caps each block's new coins by this
function, and the sum theorem is the supply bound that rule implies once
fees are shown to move existing coins only.
## `CheckTransaction` for every transaction

`CheckTransaction.lean` states Core's `CheckTransaction` clause for clause as
`Tx.CheckTransaction`, for coinbase and non-coinbase transactions alike
([Bitcoin Core v28.0, `tx_check.cpp` lines
11–60](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_check.cpp#L11-L60)):
some input, some output, the stripped-size bound in Core's weight-unit form,
the output values within `maxMoney`, no repeated prevout, and then either the
coinbase scriptSig length or no null prevout. It reuses the named predicates
of `TxStateless.lean`.

Checked claims:

- `Tx.WellFormed.not_coinbase`: a transaction satisfying the non-coinbase
  premises is not a coinbase.
- `Tx.checkTransaction_iff`: `CheckTransaction` holds exactly when the
  transaction is a coinbase satisfying `CoinbaseWellFormed`, or is not a
  coinbase and satisfies `WellFormed`.

Why it matters: Core runs one function on every transaction of a block,
while the tree has one premise record per kind of transaction. This theorem
is what lets the block rule below be stated either way.

## Block size, coinbase and transaction rules

`BlockStateless.lean` states the checks of `CheckBlock` that read only the
block, apart from the merkle check, and the weight check of
`ContextualCheckBlock`, each as a `Rule Block` with a `_check_iff` theorem
([Bitcoin Core v28.0, `validation.cpp` lines
4028–4056](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4028-L4056)
and [4270–4271](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4270-L4271)):
`blockLengthRule` (`bad-blk-length`, all three of Core's clauses: a
transaction exists, the count times 4 and the stripped size times 4 are at
most 4,000,000), `coinbaseFirstRule` (`bad-cb-missing`),
`coinbaseUniqueRule` (`bad-cb-multiple`), `checkTransactionsRule`
(`CheckTransaction` on every transaction), `legacySigOpsRule` (the existing
`legacySigOpCountRule` with Core's legacy count, unchanged) and
`blockWeightRule` (`bad-blk-weight`). `checkBlockRule` bundles the five
`CheckBlock` rules in Core's order.

Checked claims:

- One `_check_iff` per rule: each accepts exactly the blocks satisfying the
  condition Core writes, stated with the literal limits.
- `Block.coinbaseTransactions_iff`: the first transaction is a coinbase, no
  later one is, and every transaction passes `CheckTransaction`, exactly when
  the transactions are a `CoinbaseWellFormed` transaction followed by
  `WellFormed` transactions.
- `Block.strippedSize_bound_of_weight_le` and
  `Block.length_bound_of_strippedSize_bound`: the weight bound implies the
  stripped-size clause of `bad-blk-length`, which implies the
  transaction-count clause. `Block.lengthWithinLimits_of_weight_le`: with
  the weight bound, only the non-empty clause of `bad-blk-length` adds a
  requirement. The converse fails: the stripped-size clause does not bound
  the witness bytes.
- `checkBlockRule_check_iff`: the bundle accepts exactly the blocks passing
  all five rules.
- Tests (`Tests/BlockRules.lean`): a reject case for each string, the
  coinbase scriptSig bounds at 1, 2, 100 and 101 bytes, exact sizes of small
  blocks, and, under `lake test`, blocks of weight exactly 4,000,000 and
  4,000,001 and of stripped size exactly 1,000,000 and 1,000,001 bytes.

Why it matters: these are the block-wide bounds no transaction premise
implies. With them as `Rule`s, the block's shape (one coinbase, first) and
its size are requirements the block fold can carry with the same laws as
the transaction premises.

## The 32-bit indices of the script rule

`IndexWidth.lean` shows that the two counters the script rule truncates
with `UInt32.ofNat`, as Core stores them in `uint32_t`, stay below `2 ^ 32`
in a block that passes the size rules: the input index in the BIP341
signature message (Core's `in_pos`) and the opcode position tapscript
records at `OP_CODESEPARATOR` (Core's `opcode_pos`).

Checked claims:

- `Tx.CheckTransaction.toNat_ofNat_inputIndex` and
  `Block.AllCheckTransaction.toNat_ofNat_inputIndex`: under
  `CheckTransaction`, and so for every transaction of a block passing
  `checkTransactionsRule`, `UInt32.ofNat` of an input index is the index.
  Each input takes at least one byte of the 1,000,000-byte stripped size.
- `Tx.inputWitness_length_le_encode`: a witness element of an input is at
  most as long as the transaction's full serialization.
- `Block.inputWitness_length_le_maxBlockWeight`: in a block within the
  weight limit every witness element is at most 4,000,000 bytes, since the
  full serialization of each transaction is part of the block's size.
- `Block.toNat_ofNat_opcodePosition_of_inputWitness`: so the opcode position
  after a successful run of such an element as a script converts exactly
  (`toNat_ofNat_opcodePosition`, `Script/Interpreter/OpcodePosition.lean`).

- `Script.Taproot.mem_of_mem_stripAnnex` and
  `Script.Taproot.mem_of_stripAnnex_reverse_eq_cons_cons`: an element of
  the witness without its annex is an element of the witness, so the
  script `verifyTaproot` runs (the second element of the annex-free
  witness, reversed) is one. `Block.toNat_ofNat_opcodePosition_of_tapscript`
  applies the bound to that script.
- `Block.toNat_ofNat_opcodePosition_of_reflTransGen_runStep` and
  `Block.toNat_ofNat_opcodePosition_of_tapscript_reflTransGen_runStep`: the
  position at every intermediate step converts exactly, not only after a
  successful run. `Interpreter.RunStep` (`Script/Interpreter/RunStep.lean`)
  is one iteration of the run; every state reached from the start of the
  script with a token still to execute has a position below the script
  length, and `Interpreter.step_codeSeparator_tapscript` shows a tapscript
  `OP_CODESEPARATOR` executed there records `UInt32.ofNat` of exactly that
  position.

Why it matters: a wrapped counter would make the Lean rule hash a different
signature message from Core's, or record a different code separator
position. These theorems show the size rules make that unreachable for the
input index and for the opcode position at every `OP_CODESEPARATOR` the
tapscript of a Taproot spend executes.

## The merkle rule

`BlockMerkle.lean` states Core's `CheckMerkleRoot` as `Block.MerkleChecked`
over the transcription `Impl.BitcoinCore.computeMerkleRoot`
([Bitcoin Core v28.0, `validation.cpp` lines
3918–3943](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L3918-L3943);
`merkle.cpp` lines 45–73): the root over the txids is the header's
(`bad-txnmrklroot`) and the mutated flag is clear (`bad-txns-duplicate`).
This is the consensus condition. The existing `Block.merkleCommits` asks for
`Merkle.Canonical` in place of the clear flag and is strictly weaker.

Checked claims:

- `Block.merkleChecked_iff`: Core's check holds exactly when the spec
  `Merkle.root` of the txids is the header's root and the flag is clear.
- `Block.merkleCommits_of_merkleChecked`: Core's check implies
  `merkleCommits`.
- `Block.merkleCommits_and_not_merkleChecked_of_pair` and
  `Block.not_forall_merkleCommits_imp_merkleChecked`: a block of one
  transaction twice satisfies `merkleCommits` and fails Core's check, so the
  converse fails.
- `merkleRule_check_iff`: the rule accepts exactly the blocks passing Core's
  check.
- Tests (`Tests/BlockMerkle.lean`): Core's `merkle_tests.cpp` block cases
  (empty block, one transaction, repeated last transaction, left and right
  subtrees, witness root) and the merkle part of `validation_tests.cpp`
  `block_malleation`, including the 64-byte-transaction case as far as the
  merkle computation. Core's random-transaction `merkle_test` is skipped.

Why it matters: the merkle rule is what makes a header commit to one
transaction list. Stating it as Core checks it, and proving the tree's
`merkleCommits` follows, lets the binding theorems over `merkleCommits` be
used for every block consensus accepts.

## The witness commitment rule

`BlockWitness.lean` states Core's `CheckWitnessMalleation` as
`Block.WitnessMalleationChecked segwitHeight height`, following its control
flow ([Bitcoin Core v28.0, `validation.cpp` lines
3951–3997](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L3951-L3997),
called at line 4260 with the commitment expected from the SegWit height):
when the commitment is expected and the coinbase records one, the block
satisfies `Block.witnessCommits` (`bad-witness-nonce-size`,
`bad-witness-merkle-match`); otherwise, including every block before
activation, no transaction is `isSegWit` (`unexpected-witness`).
`Block.witnessCommitmentIndex` transcribes `GetWitnessCommitmentIndex`
(`consensus/validation.h` lines 164–182). The SegWit height is a parameter;
the mainnet value is `ScriptFlagParams.mainnet.segwitHeight` (481,824).

Checked claims:

- `TxOut.witnessCommitment?_isSome_iff`: an output records a commitment
  exactly when Core's byte test accepts it.
- `Block.recordedWitnessCommitment?_isSome_iff`: the coinbase records a
  commitment exactly when `GetWitnessCommitmentIndex` is not `-1`.
- `Block.coreWitnessCommitment?_eq`: the 32 bytes Core compares, at the index
  `GetWitnessCommitmentIndex` returns, are `recordedWitnessCommitment?`.
- `Block.witnessMalleationChecked_of_lt`, `_of_le_of_isSome`,
  `_of_le_of_isNone`: the rule in each of Core's three branches.
- `witnessRule_check_iff`: the rule over (height, block) accepts exactly the
  inputs satisfying `WitnessMalleationChecked`.
- Tests (`Tests/BlockRules.lean`): the witness part of `validation_tests.cpp`
  `block_malleation`, and reject cases for each of the three strings,
  including a valid commitment with witness data before activation and a
  commitment-shaped output that is accepted before activation and rejected
  at it.

Why it matters: the witness commitment is what makes the header bind the
witness bytes. The rule fixes when it is required, so the binding theorems
over `witnessCommits` apply to every SegWit block consensus accepts.

## The composed block rule without chain state

`BlockCheck.lean` composes the merkle rule, the `CheckBlock` bundle, the
witness rule and the weight rule into `blockStatelessRule segwitHeight :
Rule (Nat × Block)`, in Core's order. Only the witness rule reads the
height. The header checks, `bad-txns-nonfinal`, `bad-cb-height` and
everything in `ConnectBlock` are not part of it.

Checked claims:

- `blockStatelessRule_check_iff`: the composed rule accepts (height, block)
  exactly when the block passes Core's merkle check, the five `CheckBlock`
  rules, the witness rule at that height, and the weight rule.
- `Block.statelessChecks_iff`: the same, with the transaction checks as a
  `CoinbaseWellFormed` coinbase followed by `WellFormed` transactions.
- `Block.merkleCommits_of_blockStatelessRule`: an accepted block satisfies
  `merkleCommits`.
- Fixture (`lake test`): block 481824 passes the composed rule at height
  481,824 and fails it at 481,823, where its witness data is unexpected.

Why it matters: this is the part of block acceptance that reads only the
block. The block fold adds the header, finality, BIP34 and `ConnectBlock`
requirements to it.

## Block finality

`BlockFinality.lean` states Core's absolute-lock-time check of a block as a
`Rule` over a height, the previous headers tip-first, and the block
([Bitcoin Core v28.0, `validation.cpp` lines
4220–4240](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L4220-L4240)):
every transaction, the coinbase included, passes `IsFinalTx` ([`tx_verify.cpp`
lines 17–37](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L17-L37))
at the block's height and a cutoff that is the parent's median time past
from the CSV height on (419,328 on mainnet) and the block's own time before
it. `IsFinalTx` is the lock-time checker `TxBody.isLockTimeSatisfied`,
whose raw-field form is `TxBody.lockTimeSatisfied_iff_core`; the duplicate
raw transcription `TxBody.isFinal` was retired, and so was the lock-time
field of `Tx.Admissible`, which covered non-coinbase transactions only.
`TxBody.finalityRules` always requires block-time finality as well; this
rule is Core's check as Core makes it.

Checked claims:

- `lockTimeCutoff_eq_timeFor`, `blockFinalityRule_holds_iff`: Core's cutoff
  is the time `lockTimeClock` selects, and the rule holds exactly when every
  transaction satisfies `LockTimeSatisfied` with that clock.
- `blockFinalityRule_holds_of_finalityRules`: the bundle
  `TxBody.finalityRules` at the CSV height implies the rule.
- `blockFinalityRule_holds_iff_finalityRules`: for a block whose time is
  after its parent's median time past (`time-too-old`), the rule and the
  bundle agree at every height.
- `TxBody.lockTimeSatisfied_of_single_input_iff`,
  `blockFinalityRule_not_holds_of_single_input`: a one-input transaction,
  such as a coinbase, is final exactly when its lock time is zero or has
  passed or its input's sequence is `0xffffffff`; a coinbase whose sequence
  is not `0xffffffff` and whose nonzero height lock is at least the block's
  height makes the block fail.

Tests: `Tests/BlockFinality.lean` transcribes the `IsFinalTx` checks of
Core's `CreateNewBlock_validity` (`src/test/miner_tests.cpp` lines
473–492) on a hand-built 111-header chain, and checks the cutoff switching
at the CSV height, coinbase lock times, a block failing `time-too-old` that
the rule accepts and the bundle rejects, the mainnet genesis block, and the
coinbase of block 481,824.

Why it matters: block acceptance must apply this check to every
transaction, including the coinbase, which no per-transaction premise in
the tree covered. Under the header timestamp rule the existing
per-transaction bundle and Core's block check are the same requirement, so
the composed block rule can use either.

## Ancestors by height

`Ancestor.lean` gives `CBlockIndex::GetAncestor(height)` ([Bitcoin Core
v28.0, `chain.h` lines
324–325](https://github.com/bitcoin/bitcoin/blob/v28.0/src/chain.h#L324-L325))
over the tip-first list of a block's previous headers. Genesis has height 0,
so for a list that starts at genesis the list of a block at `height` has
`height` headers. `ancestorHeaders height previous a` drops the first
`height - 1 - a` headers, leaving the ancestor at `a` and its own
ancestors, and `ancestorMedianTimePast` is that list's median time past.
The lookup is total: for `a` at least `height` it returns the whole list,
a case BIP68 never reaches because a spent coin is never above the block
spending it.

Checked claims:

- `ancestorHeaders_parent`: the ancestor at `height - 1` is the parent.
- `head?_ancestorHeaders`: when the height is the number of previous
  headers, the head of the list of an ancestor below it is the header at
  that index from the genesis end.
- `ancestorHeaders_length`: with `height` previous headers, the list of an
  ancestor at `a < height` has `a + 1` headers.
- `ancestorHeaders_append`, `ancestorMedianTimePast_append`: more headers
  on top, with the height raised by their number, do not change the list or
  the median time past of an ancestor below the old height.

Why it matters: BIP68 time locks, the BIP34 hash check and the difficulty
retarget all read an ancestor at a given height, and this states once what
that ancestor is in the list representation.

## BIP68 sequence locks

`SequenceLocks.lean` transcribes `CalculateSequenceLocks`,
`EvaluateSequenceLocks` and `SequenceLocks` ([Bitcoin Core v28.0,
`tx_verify.cpp` lines
39–110](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L39-L110))
and states their use in `ConnectBlock` ([`validation.cpp` lines 2581–2585
and
2638–2646](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2581-L2646))
as a `Rule` over a height, the previous headers, the block, and one coin
list per transaction. Locks are enforced from the CSV height on for
transactions of version at least 2, compared unsigned since v28.0's
`version` is a `uint32_t`. Inputs with the disable bit are skipped; a type
bit gives a time lock from the median time past of the ancestor below the
coin's block, and otherwise a height lock from the coin's height. The lock
pair is an `Int × Int` starting at `(-1, -1)`, as in Core. The coinbase is
skipped, and the coin lists must be aligned with the transactions, which
the lists `UtxoSet.blockSpentCoins?` computes always are.

Checked claims:

- `calculateSequenceLocks_of_not_enforced`, `sequenceLocks_of_not_enforced`,
  `sequenceLocksRule_holds_of_lt`: without the flag, with a version below 2,
  or below the CSV height, nothing is enforced.
- `sequenceLocks_of_disabled`: a transaction whose inputs all have the
  disable bit set passes.
- `sequenceLocks_iff`, `sequenceLocks_heightLock_iff`: when enforced, a
  transaction passes exactly when every height lock satisfies coin height
  plus lock at most the block's height and every time lock satisfies
  ancestor median time past plus lock seconds at most the parent's median
  time past.
- `evaluateSequenceLocks_mono`, `sequenceLocks_of_append`: a satisfied lock
  stays satisfied at larger heights and median times past, and so on top of
  more headers that satisfy the timestamp rule.
- `spentCoinsAligned_of_blockSpentCoins?`: the coins `blockSpentCoins?`
  computes are aligned with the block's transactions.

Tests: `Tests/SequenceLocks.lean` transcribes the relative-lock checks of
Core's `CreateNewBlock_validity` (`src/test/miner_tests.cpp` lines
421–506) on a hand-built chain, including the median-time-past adjustment
of lines 459–470, and runs the block rule on a block whose coins come from
`blockSpentCoins?`, with a coin created earlier in the same block.

Why it matters: this is the last `bad-txns-nonfinal` check of block
acceptance, and the one relative lock times (payment channels, CSV scripts)
depend on. The monotonicity theorem is the property such protocols rely
on: once a relative lock has matured, a longer chain does not undo it.

## Block fees and the coinbase amount

`BlockReward.lean` states the two fee rules of `ConnectBlock` over the coin
lists `UtxoSet.blockSpentCoins?` computes: `bad-txns-accumulated-fee-outofrange`
(the running sum of the fees of the non-coinbase transactions stays in
`MoneyRange`, [Bitcoin Core v28.0, `validation.cpp` lines
2628–2633](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2628-L2633))
and `bad-cb-amount` (the first transaction's output value is at most the
fees plus `blockSubsidy`, [lines
2688–2693](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2688-L2693)).
A transaction's fee is its coins' value minus its output value
(`CheckTxInputs`, [`tx_verify.cpp` lines
197–203](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L197-L203)).
Each rule comes in two forms: over (coin lists, block), requiring one coin
list per transaction, and over (UTXO set, block), computing the lists and
failing when a coin is missing.

The supply bound is stated over `BlockSupplyPremises`, which collects the
facts it reads from several rules (coin lists exist, only the first
transaction is coinbase-shaped, spent outpoints are distinct within each
transaction, inputs cover outputs, the coinbase amount rule), over the
tree's fold `UtxoSet.applyTxs`. The composed block rule threads Core's fold
instead; its version of the premises is `BlockSupplyPremisesCore`
(`BlockCoreView.lean`), which `BlockConnects.supplyPremises` supplies, and
the bound over valid chains is `ValidChain.totalValue_mainnet_lt_maxMoney`
([Connecting a block](#connecting-a-block)).

Checked claims:

- `Tx.spentCoins?_coinsValue`: the value of a transaction's looked-up coins
  is the sum of the values the set holds at its spent outpoints.
- `runningFeesInRange_iff`, `blockFeesRule_check_eq_running`: Core's
  running fee check passes exactly when the final sum is at most `maxMoney`.
- `blockFeesRule_holds_iff`, `coinbaseAmountRule_holds_iff`: the forms of
  the two coin-list rules, which `BlockConnects` applies to the coin lists
  of Core's running view.
- `blockFees_add_sum_valueOut`, `sum_valueOut_le_of_coinbaseAmount`: value
  conservation for a block; its transactions' output value is at most the
  value of the coins they spend plus the subsidy.
- `UtxoSet.totalValue_applyTxs_add_le`,
  `UtxoSet.totalValue_applyTxs_le_of_supplyPremises`: a block satisfying the
  premises raises the set's total value by at most its subsidy.
- `UtxoSet.totalValue_applyBlocks_le`,
  `UtxoSet.totalValue_applyBlocks_mainnet_lt_maxMoney`: after any chain of
  such blocks the total value is at most the initial total plus the
  subsidies; on mainnet from the empty set it is at most
  2,099,999,997,690,000 satoshis, below `maxMoney`.

Tests: `Tests/BlockReward.lean` checks block 170 (zero fees, a 50 BTC
coinbase at a 50 BTC subsidy) and hand-built blocks that accept and reject
for each reject string, including two fees each within `maxMoney` whose sum
is not. `Tests/BlockRewardFixture.lean` (under `lake test`) computes the
fees of mainnet block 769,436 from coins bound to it by txid and checks
both rules; the coins' provenance and prior unspentness are not known, so it
exercises the fee arithmetic and not the input rules.

Why it matters: this is the monetary rule of a block, and the supply bound
is the statement that no chain the rules accept holds more than the sum of
the subsidies.

## BIP30

`Bip30.lean` transcribes `ConnectBlock`'s BIP30 check ([Bitcoin Core v28.0,
`validation.cpp` lines
2505–2577](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2505-L2577))
as `bip30Rule`, over (previous headers tip-first, set before the block,
block). The check is enforced unless the block is one of the two
`IsBIP30Repeat` blocks or its chain has `BIP34Hash` at the BIP34 height,
and it is enforced again from `BIP34_IMPLIES_BIP30_LIMIT` (1,983,702) on.
When enforced, no output of any transaction of the block, the coinbase
included, may be keyed by an outpoint of the set before the block
(`bad-txns-BIP30`). The ancestor at the BIP34 height is read with
`ancestorHeaders` (`Ancestor.lean`), guarded by the test that the BIP34
height is below the block's height; the separate `ancestorHash?` lookup was
retired.

The existing `Tx.Admissible.creates_do_not_overwrite` is unchanged. It
differs from the block rule in four ways: it covers non-coinbase
transactions only, reads the running set, applies at every height, and has
no exceptions. The block rule with distinct txids implies it for every
transaction; the converse fails for a coinbase recreating an unspent output
and for a transaction that spends an unspent output a later transaction of
the block recreates. Where Core does not check BIP30, a non-coinbase
overwrite makes Core's `AddCoin` throw, while the Lean fold replaces the
coin; `overwrite_source` shows such an overwrite needs a repeated txid,
and `ChainFreshOutpoints.lean` (below) rules it out over a valid chain under
named hypotheses.

Checked claims:

- `bip30Rule_holds_iff`, `bip30Enforced_iff`,
  `bip30Rule_holds_of_not_enforced`: the rule and when it is enforced.
- `mainnet_bip30Enforced_of_le_bip34Height`,
  `mainnet_bip30Enforced_of_limit_le`,
  `mainnet_not_bip30Enforced_of_ancestor`,
  `mainnet_not_bip30Enforced_of_repeat`: the mainnet cases.
- `UtxoSet.mem_applyTxs`: an outpoint after a list of transactions was in
  the set before or is created by one of them.
- `createsNoUnspent_running_of_createsNoUnspent`: the block rule and
  distinct txids give the per-transaction condition for every transaction.
- `not_createsNoUnspent_of_mem`, `spend_then_recreate`: the two cases where
  the per-transaction condition holds and the block rule fails.
- `overwrite_source`: an overwrite in the running set comes from a coin in
  the set before the block with the same txid, or from an earlier
  transaction of the block with an equal body or a double-SHA-256 collision.

Tests: `Tests/Bip30.lean` runs a repeated coinbase through the enforced
case, the repeat exception (with a repeat list naming the hand-built block),
the BIP34 skip window and the limit, and the spend-then-recreate block. The
mainnet duplicate-coinbase blocks 91,722, 91,812, 91,842 and 91,880 are not
in the tree, so the mainnet repeat exception is checked by theorem only.

Why it matters: BIP30 keeps an unspent output from being replaced by a
transaction with the same txid, which would make the first output
unspendable; the composed block rule needs Core's exact enforcement schedule,
not the height-free per-transaction condition.

## Signature-operation cost at connect time

`BlockSigOpsConnect.lean` restates `bad-blk-sigops` as `ConnectBlock`
evaluates it ([Bitcoin Core v28.0, `validation.cpp` lines
2649–2657](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2649-L2657)):
Core's `GetTransactionSigOpCost` under the block's script flags, with one
coin list per transaction. This is the rule `BlockConnects` carries. The
bound `BlockSigOpCostWithinLimit` sums over `List.zipWith` and so on its
own drops transactions that have no coin list; the length conjunct closes
that gap. The truncating `blockSigOpCostRule` that stated the bound alone
as a rule was retired, and so was the form over (UTXO set, block) that
computed the coin lists with the tree's `UtxoSet.blockSpentCoins?`.

Checked claims:

- `connectBlockSigOpCostRule_holds_iff`,
  `connectBlockSigOpCostRule_holds_iff_of_length_eq`,
  `connectBlockSigOpCostRule_check_eq_false_of_length_ne`: the coin-list
  rule requires one list per transaction and is then the bound with Core's
  cost under the block's flags.
- `connectBlockSigOpCostRule_check_eq_running`,
  `connectBlockSigOpCostRule_check_eq_false`: its checker is the length
  comparison followed by Core's running check, and a summed cost above
  80,000 fails it.
- `legacySigOpCountRule_holds_of_connectBlockSigOpCostRule`: a block that
  passes it passes the `CheckBlock` legacy count rule.

Tests: `Tests/BlockSigOpsConnect.lean` checks block 170 and a hand-built
block whose cost sits at 80,000 and at 80,004 depending on the P2SH redeem
script its coin selects, a case the legacy count rule does not see.

Why it matters: the composed block rule needs the signature-operation limit
over the coins the UTXO set supplies, without the silent truncation of the
existing pairing.

## The input checks of a block

`BlockInputs.lean` folds Core's `CheckTxInputs` over a block ([Bitcoin Core
v28.0, `validation.cpp` lines
2618–2626](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2618-L2626),
[`tx_verify.cpp` lines
164–205](https://github.com/bitcoin/bitcoin/blob/v28.0/src/consensus/tx_verify.cpp#L164-L205)).
`Tx.InputsValid` (`InputsValid.lean`) is the five premises
`missingorspent`, `premature-spend-of-coinbase`, `inputvalues-outofrange`,
`in-belowout` and `fee-outofrange`; `Tx.Admissible` extends it with the
no-overwrite and script premises, which belong to the BIP30 rule and the
block script rule.
`BlockInputsValid` requires `InputsValid` of every transaction that is not
coinbase-shaped against the set after the transactions before it.

Checked claims:

- `UtxoSet.checkBlockInputs_iff`, `blockInputsRule_holds_iff`: the
  checkers decide the block-level premises.
- `Tx.admissible_iff_inputsValid`: `Admissible` is `InputsValid` and the
  other two premises.
- `Tx.not_coinbase_of_wellFormed`: a well-formed transaction is not
  coinbase-shaped.
- `UtxoSet.applyChecked_eq_some_iff_inputsValid`: the guarded step in terms
  of `InputsValid`, with the provenance `applyTxs` stamps.
- `UtxoSet.foldlM_applyChecked_eq_some_iff`,
  `blockInputsValid_of_foldlM_applyChecked`: folding the guarded step
  succeeds exactly when each transaction is well formed and admissible
  against the running set, ends at `applyTxs`, and gives the block fold.
- `BlockInputsValid.valueOut_le`: the block fold gives the cover premise of
  the supply bound for the coin lists `blockSpentCoins?` computes.

Tests: `Tests/BlockInputs.lean` has an accepting and a rejecting hand-built
block for each reject string except `fee-outofrange`, which cannot fail
while the input value is within `maxMoney`.

Why it matters: the composed block rule needs the input checks as a fold
against the running set, separate from the premises that belong to other
block-level rules.

## The `MoneyRange` checks on inputs and fees on a reachable state

`InputMoneyRange.lean` proves that on a valid chain the two input
`MoneyRange` premises of `Tx.InputsValid`, `input_values_bounded`
(`bad-txns-inputvalues-outofrange`) and `fee_bounded`
(`bad-txns-fee-outofrange`), cannot fail at any position of any block for a
transaction with distinct inputs: they follow from the inputs being present
and mature and covering the outputs. The block's accumulated fee check
(`bad-txns-accumulated-fee-outofrange`, the `fees` conjunct of
`BlockConnects`) cannot fail either, given that Core's coin lists for the
block exist; that existence is a hypothesis of the theorem and is not
derived from the input checks here. The results hold for any parameters
satisfying `ChainParams.SubsidyBelowMaxMoney`, a halving interval from 1 to
210,000, which covers mainnet and the four other networks
(`Networks/ValidChain.lean`). The checks themselves are unchanged.

The bound is not on the running view's total value, which can exceed
`maxMoney`: the coinbase may claim the fees of later transactions while the
coins paying them are still in the view. It is on `UtxoSet.matureValue`,
the value of the view's coins that are mature at the block's height. The
coinbase's own outputs are not mature there, and a transaction that passes
the input checks removes mature coins worth its input value and adds at
most its output value, so the measure falls by at least the transaction's
fee and never grows inside a block. Before the block it is at most the
set's total value, below `maxMoney` on a valid chain. A transaction can
only spend mature coins, so its input value is below `maxMoney`, and its
fee, at most its input value, is too. Summing the falls over the block, the
fees of all its transactions are at most the mature value before the block,
so their sum is below `maxMoney`.

The output-side checks of `CheckTransaction` (`bad-txns-vout-toolarge`,
`bad-txns-txouttotal-toolarge`) are not redundant and are not touched.

Checked claims:

- `UtxoSet.matureValue_le_totalValue`: the mature coins of a set are worth
  at most its total value.
- `UtxoSet.spentValue_le_matureValue`: coins at distinct outpoints, mature
  where present, are worth at most the mature value.
- `UtxoSet.matureValue_applyCore_le_of_coinbase`,
  `UtxoSet.matureValue_applyCore_le_of_inputsValid`: Core's action of a
  coinbase-shaped transaction, or of one with distinct inputs that passes
  the input checks, does not raise the mature value at that height.
- `UtxoSet.matureValue_applyCore_add_fee_le_of_cover`: Core's action of a
  transaction with distinct, mature inputs covering its outputs lowers the
  mature value by at least its fee.
- `BlockConnects.matureValue_applyTxsCore_take_le`: in a block that
  connects, the running view's mature value at every position is at most
  the total value of the set before the block.
- `UtxoSet.matureValue_applyCore_le_of_cover`,
  `UtxoSet.matureValue_applyTxsCore_take_le`: the step and fold bounds with
  only the presence-free premises (distinct, mature inputs covering the
  outputs) assumed.
- `UtxoSet.blockFees_add_matureValue_le`,
  `BlockInputsValidCore.blockFees_le_totalValue`: when Core's coin lists for
  a block exist and its non-coinbase transactions have distinct inputs and
  pass the input checks, their fee sum is at most the total value of the set
  before the block.
- `ValidChain.spentValue_lt_maxMoney`, `ValidChain.spentValue_lt_maxMoney_mainnet`:
  on a valid chain under `ChainParams.SubsidyBelowMaxMoney`, and on mainnet,
  a transaction with distinct inputs mature at the block's height spends
  less than `maxMoney` in total and in each input, at every position.
- `ValidChain.inputsValid_iff`, `ValidChain.inputsValid_iff_mainnet`: there,
  `Tx.InputsValid` holds exactly when the inputs are present, mature and
  cover the outputs.
- `ValidChain.blockInputsValidCore_iff`,
  `ValidChain.blockInputsValidCore_iff_mainnet`: there, for any block whose
  non-coinbase transactions have distinct inputs (a `CheckTransaction`
  rule), the block's input checks from the chain's final state hold exactly
  when they hold with the two `MoneyRange` premises dropped. The block need
  not connect otherwise.
- `ValidChain.blockFees_lt_maxMoney`, `ValidChain.feesRule_holds_of_inputs`:
  there, for any block whose non-coinbase transactions have distinct inputs
  and pass the input checks from the chain's final state, and for which
  Core's coin lists exist, the fee sum is below `maxMoney` and the `fees`
  conjunct of `BlockConnects` holds.
- `BlockInputsValidCore.exists_blockSpentCoinsCore?`,
  `ValidChain.feesRule_holds_of_blockInputsValidCore`: when a block's
  non-coinbase transactions pass the input checks against Core's running
  view, Core's coin lists for it exist; so on such chains the `fees`
  conjunct of `BlockConnects` holds for any block whose non-coinbase
  transactions have distinct inputs and pass the input checks, with no
  hypothesis on the coin lists.

Why it matters: the fork-choice stack's block rule keeps Core's checks as
written, and this says which of them carry weight on the chains it ranks.
The input-side `MoneyRange` checks never reject a block of a valid chain
that the other input checks accept, on any of the five networks, and the
accumulated-fee check never rejects a block that passes the input checks,
so a proof about such chains can drop them.

## Core's block fold without unspendable outputs

`BlockUnspendable.lean` folds `UtxoSet.applyCore` over a block
(`UtxoSet.applyTxsCore`) and relates it to the tree's fold. The two sets
stay related only when every transaction's created outpoints are fresh:
where BIP30 is skipped, an unspendable output recreating an unspent
outpoint (a repeated txid) leaves the old coin in Core's set and replaces
it in the tree's.

Checked claims:

- `UtxoSet.FilteredOf.applyTxs`, `UtxoSet.filteredOf_applyTxs_empty`:
  Core's fold is the tree's fold with unspendable coins removed, given
  distinct created outpoints fresh in the running set (the freshness
  `createsNoUnspent_running_of_createsNoUnspent` supplies).
- `spentCoins?_filteredOf`: when the tree's set finds a transaction's coins,
  Core's set finds the same coins, or `scriptCheck` rejects an input with
  those coins under every flag set.
- `UtxoSet.filteredOf_self_iff`, `UtxoSet.FilteredOf.self_applyCore`,
  `UtxoSet.FilteredOf.self_applyTxsCore`: a set holding only spendable coins
  keeps holding only spendable coins under Core's action, with no freshness
  hypothesis.

Tests: `Tests/Unspendable.lean` transcribes the unspendable cases of Core's
`coins_tests.cpp` simulation, checks the `IsUnspendable` boundaries, and
runs a block that spends an `OP_RETURN` output.

Why it matters: the tree's fold inserts every output and Core's does not,
so the composed block rule has to say which one it reads; these theorems
say exactly where the two agree.

## Core's running view inside a block

`BlockCoreView.lean` computes the coins each transaction of a block spends
from Core's running view: `UtxoSet.blockSpentCoinsCore?` threads
`UtxoSet.applyCore` through the block, as `ConnectBlock` calls
`UpdateCoins` after each transaction ([Bitcoin Core v28.0, `validation.cpp`
line
2679](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2679)).
Beside it are the input checks against the same view
(`BlockInputsValidCore`) and the supply bound under Core's fold
(`BlockSupplyPremisesCore`). `BlockConnects` reads these, so its in-block
set is Core's by definition; the existing computations over the tree's
fold are unchanged.

Checked claims:

- `UtxoSet.blockSpentCoinsCore?_eq_some_iff`: the coin list of transaction
  `i` is its lookup in the set after the first `i` transactions under
  `UtxoSet.applyTxsCore`.
- `spentCoinsAligned_of_blockSpentCoinsCore?`: the lists are aligned with
  the transactions.
- `UtxoSet.checkBlockInputsCore_iff`, `BlockInputsValidCore.valueOut_le`:
  the checker decides the input fold against Core's view, which gives the
  cover premise of the supply bound.
- `UtxoSet.totalValue_applyCore_le`,
  `UtxoSet.totalValue_applyTxsCore_le_of_supplyPremisesCore`: under Core's
  fold, a block satisfying the premises raises the set's total value by at
  most its subsidy.
- `UtxoSet.FilteredOf.inputCoins?_of_core`,
  `UtxoSet.FilteredOf.inputCoins?_of_spendable`: in related sets, a
  transaction's coins found in Core's set are found in the tree's, and its
  coins found in the tree's set, all spendable, are found in Core's. The
  block-level theorems relating the tree's coin lists to Core's were
  retired with the rules over the tree's lists.

Tests: `Tests/ConnectBlock.lean` connects a block in which an `OP_RETURN`
output recreates an unspent outpoint with BIP30 skipped and a later
transaction spends that outpoint: the block connects, as in Core, while the
script rule over the tree's set rejects it.

Why it matters: the composed block rule reads the view Core reads, so the
recreated-outpoint case is not a difference from Core, and the supply bound
holds for the states `BlockConnects` produces.

## Connecting a block

`ChainState.lean`, `ConnectBlock.lean` and `ValidChain.lean` compose the
block rules above into the statement of what Bitcoin Core v28.0 accepts on
mainnet. A `ChainState` is the chain's headers (tip-first, the genesis
header last) and Core's coin set, built with `UtxoSet.applyTxsCore` so that
unspendable outputs never enter it. `ChainState.genesis` is the genesis
header with an empty coin set: Core never connects the genesis block
([`validation.cpp` lines
2451–2455](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2451-L2455)).
`BlockConnects pow params s b` has one field per rule group, each an
existing rule at the state's height, headers and coin set, the coin-reading
rules over Core's running view inside the block (`BlockCoreView.lean`): the header rule
(`AcceptBlockHeader`, with the BIP94 timewarp check), the signet
block-solution rule (holding for every block off signet), the stateless rule (`CheckBlock` and the witness and
weight checks), BIP34, absolute lock time with the BIP113 cutoff, BIP30 by
Core's schedule, the `CheckTxInputs` checks, the accumulated fee, BIP68, the
signature-operation cost and the scripts under the flags
`GetBlockScriptFlags` derives from the height and hash, and the coinbase
amount. `connectBlock` runs them in that order, computing the coin lists
once, and reports the first that fails. `ValidChain` folds `BlockConnects`
from the genesis state, and `PreferredBlockChain` is `Preferred` with
block-chain validity.

The module header of `ConnectBlock.lean` maps each check Core v28.0 makes
on mainnet in `AcceptBlockHeader`, `CheckBlock`, `ContextualCheckBlock`,
`ConnectBlock` and chain selection, 44 rows, to the field that covers it,
or says why none does: the block-index cache, checkpoints,
`too-little-chainwork`, undo data and the chain-activation commands are
local; version bits are
read by no v28.0 rule on any network
([Other networks and version bits](#other-networks-and-version-bits)).
Three differences from Core remain. Where
BIP30 is skipped, a non-coinbase transaction recreating an unspent
outpoint with a spendable output makes Core throw, while the successor
state replaces the coin; on a valid chain this cannot happen unless the
chain breaks `NoTxidCollision` or `PreBip34CoinbaseRepeatsUnspent` (see
the next section). `time-too-new` reads
the node clock and is not checked. Assumevalid makes a default Core node
skip scripts deep below the assumevalid block; `scripts` always runs.

The `iff` theorems relate the executable checker `connectBlock` to
`BlockConnects`; agreement of `BlockConnects` with Core is by transcription,
with a source citation per conjunct, and by tests. Real mainnet blocks are
folded through height 14,131. Real blocks at the soft-fork heights above it
(BIP30 exceptions, BIP34, DERSIG, CHECKLOCKTIMEVERIFY, CSV and both script
flag exceptions) connect from states built for each; the activation blocks
isolate none of DERSIG, CHECKLOCKTIMEVERIFY and CSV, but the later real
blocks 388,383, 388,432 and 419,464 do, each with a transaction mutated
under a forged header and failing with the rule's script error or
`bad-txns-nonfinal (BIP68)` (the 388,432 and 419,464 cases run only with
`BTCLEAN_FULL_SOFT_FORK_BLOCKS=1`). SegWit's block 481,824 connects through
the composed rule with `BTCLEAN_FULL_BLOCK_481824=1`, its coins recorded at
height 0; block 769,436 runs one rule at a time, outside a chain state. All rules
also run on the synthetic chain of `Tests/ConnectBlock.lean`.

Checked claims:

- `connectBlock_eq_some_iff`: `connectBlock pow params s b = some s'`
  exactly when `BlockConnects pow params s b` and `s'` is
  `s.successor b`.
- `connectBlock_eq_none_iff`, `connectBlockVerdict_eq_error`,
  `connectBlockVerdict_eq_error_first`: the function fails exactly when the
  block does not connect, and the reported name is the first rule that
  fails.
- `blockConnectsRule_holds_iff`: the bundled rule is `BlockConnects`.
- `BlockConnects.spentCoins_spendable`: in a block that connects, every
  spent coin has a spendable scriptPubKey.
- `BlockConnects.supplyPremises`, `BlockConnects.totalValue_successor_le`:
  a block that connects satisfies the premises of the supply bound under
  Core's fold and raises the coin set's value by at most its subsidy.
- `BlockConnects.outputs_length_le`: every transaction of a block that
  connects has at most `2 ^ 32` outputs, from the stateless conjunct.
- `not_blockConnects_of_blockSpentCoinsCore?_eq_none`: a block for which
  Core's running view gives no coin lists does not connect.
- `ChainState.filteredOf_genesis`, `ChainState.filteredOf_successor`,
  `ChainState.filteredOf_successors`: no state reached from the genesis
  state holds an unspendable coin.
- `BlocksConnect.totalValue_successors_le`,
  `ValidChain.totalValue_mainnet_lt_maxMoney`: after any valid mainnet
  block chain, the coin set is worth at most 2,099,999,997,690,000
  satoshis, below `maxMoney`.
- `ValidChain.totalValue_lt_maxMoney`: under any parameters satisfying
  `ChainParams.SubsidyBelowMaxMoney`, the coin set after a valid block chain
  is worth at most the halving interval times 9,999,999,989 satoshis, below
  `maxMoney`.
- `connectBlocks_eq_some_iff`, `checkValidChain_iff`: the fold of
  `connectBlock` and the chain checker decide `BlocksConnect` and
  `ValidChain`.
- `ValidChain.validHeaderChain`: the headers of a valid block chain form a
  `ValidHeaderChain`, so every header-chain theorem applies to them.
- `ValidChain.blockChainWork_lt`, `preferredBlockChain_extend`: a valid
  one-block extension has more work, and replaces a preferred chain as the
  preferred one.
- `PreferredBlockChain.blockChainWork_eq`, `not_preferredBlockChain_of_lt`,
  `exists_preferredBlockChain`, `isPreferredBlockChain_iff`: the fork-choice
  theorems for block chains.
- `preferredBlockChain_iff_coreBlockChainWork`,
  `preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork`
  (`BlockChainWorkBound.lean`): when every valid candidate has work below
  `2 ^ 256`, block-chain preference with Core's wrapped `nChainWork`
  (`coreBlockChainWork`) is preference with the unbounded work, with or
  without a tie break; no length bound is assumed.
- `ValidChain.mainnet_blockChainWork_lt_of_length_le`,
  `ValidChain.mainnet_coreBlockChainWork_lt_iff_of_length_le`,
  `mainnet_preferredBlockChain_iff_coreBlockChainWork_of_length_le`,
  `mainnet_preferredWithTieBreak_blockChainWork_iff_coreBlockChainWork_of_length_le`:
  a valid mainnet block chain of at most 216,063 blocks has work below
  `2 ^ 256`, so among such candidates Core's comparison and the unbounded
  one agree, with or without a tie break.

Tests: `Tests/MainnetFold.lean` (under `lake test`) folds `connectBlock`
over mainnet genesis through block 14,131 from btcd's pinned test-data
file, through the hash-map checker of `ConnectBlockFast.lean`, and at block
170 checks seven mutations of the block or the state against the rule they
must fail. A mutated header misses mainnet proof of work, so those cases
cannot isolate a header rule. `Tests/ConnectBlock.lean` builds a synthetic
chain with every rule active from the first blocks and an easy proof-of-work
limit, and checks one mutation per rule group, including a header time below
the median time past, and the recreated-outpoint block.
`Tests/SoftForkBlocks.lean` connects fourteen real blocks (eight under
plain `lake test`, all fourteen with `BTCLEAN_FULL_SOFT_FORK_BLOCKS=1`) at and after the soft-fork heights (91,722 to 692,261, all but
481,824), each from a state with the real headers its rules read,
stand-ins elsewhere, and only the coins it spends, and fails at least one
mutation per block with its named rule.

Why it matters: this is the statement the fork-choice stack needs. A chain
is valid exactly when every block passes every rule Core enforces, the
validity is decidable by a function proved equal to it, and preference over
valid block chains inherits the header-chain theorems.

## Selecting Waystone

[Waystone.lean](Waystone.lean) selects the script rule for the candidate
block. Set `waystoneHeight := some first` on a copy of `ChainParams` to
apply the [pinned drafts](../Script/Pq/Wayscript/README.md) at height
`first` and above. The default is `none` on every network. The draft
leaves deployment open. The height is an input to the model.

- `params.scriptCheckAt height hash` supplies the `ScriptCheck` argument
  for `Tx.isAdmissible` and `UtxoSet.applyChecked`. It first applies the
  usual flags, including block hash exceptions. When WITNESS and the fork
  are active it also checks native v2 programs of exactly 32 bytes.
- `params.scriptsRule` checks the same spent coins as the other block
  rules. `connectBlockVerdict`, `connectBlocks` and `checkValidChain`
  use it, as do `fastConnectBlockVerdict` and `fastConnectBlocks`.
  The per-input budget is independent of the block sigop cost rule.
- [Tests.WaystoneConsensus](../../Tests/WaystoneConsensus.lean) runs
  signed inputs and a synthetic chain on both sides of activation.
  Replay it with `lake build Tests.WaystoneConsensus Tests.AxiomAudit`.

### Checked claims

- `scriptCheckAt_other` preserves every non-P2MR verdict. Under full flags
  and activation, `scriptCheckAt_wayscript` agrees with the standalone
  interpreter on aligned inputs. `scriptsRule_inactive` gives the old rule
  before activation.
- [WaystoneChain.lean](WaystoneChain.lean) proves `connectBlock_inactive`
  for both acceptance and rejection. `connectBlock_withoutWaystone`
  preserves the entire successor state of an accepted block.
  `checkValidChain_withoutWaystone` shows that every accepted chain still
  passes with the deployment removed.

**Why it matters.** The same block fold can compare two deployments on
identical data, including spends of coins created earlier in the block.
The proofs establish a soft-fork restriction relative to this model.
The [Core correspondence limits](#connecting-a-block) still apply.
The Go proofs for the base script loop do not establish equivalence for
a btcd implementation of the proposed fork.

## Fresh outpoints and repeated txids

`BlockFreshOutpoints.lean` and `ChainFreshOutpoints.lean` settle the
row-34 difference: a created outpoint that is already unspent. Both rest on
two named hypotheses, never axioms. `NoTxidCollision txs` says no two of
the listed transactions have serializations that collide under double
SHA-256; it is collision resistance restricted to the transactions at hand,
because the global `CollisionResistant Sha256.sha256d` is false for a
function into 32-byte strings and would make every theorem vacuous.
`PreBip34CoinbaseRepeatsUnspent` says that below 1,983,702 a block whose
coinbase repeats a coinbase from below the BIP34 height recreates only
unspent outpoints where its output is spendable (Core never adds an
unspendable output, so its outpoint is never in the set). On mainnet that
is blocks 91,842 and 91,880, which Core's
comment at [`validation.cpp` lines
2507–2511](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2507-L2511)
says overwrote the first coinbase before it was spent; that no other block
repeats such a coinbase is a fact about mainnet's data, which
`PreBip34CoinbaseRepeats.lean` (below) reduces to smaller named facts.

Inside one block, the BIP30 condition and no collision give pairwise
distinct txids by strong induction: a repeated body respends an outpoint its
earlier copy spent, so a transaction between them recreated it, a repeat
with a smaller later index or an overwrite of the set before the block.
Over a chain, the invariant `SpentStaysSpent` (every coin has the txid of an
earlier transaction; an outpoint a non-coinbase transaction spent never
returns) plays the role of the BIP30 condition where Core skips it.
Coinbases from the BIP34 height are distinct by their height push. From the
limit on BIP30 is enforced, and the invariant is not needed (it can fail
there: Core accepts a repeat of a spent pre-BIP34 coinbase).

Checked claims:

- `NoTxidCollision.body_eq`, `NoTxidCollision.of_collisionResistant`: equal
  txids mean equal bodies without a collision, and collision resistance of
  `sha256d` gives the hypothesis.
- `UtxoSet.mem_applyTxsCore_take`,
  `UtxoSet.mem_applyTxsCore_take_of_mem_spends`: an outpoint in Core's
  running set was in the set before the block or created earlier, and once
  spent it returns only by being created again.
- `BlockConnects.txid_ne_of_createsNoUnspent`: a block that connects with
  the BIP30 condition and no collision has pairwise distinct txids.
- `BlockConnects.fresh_of_createsNoUnspent`,
  `BlockConnects.coreFresh_of_createsNoUnspent`,
  `BlockConnects.fresh_of_bip30Enforced`: such a block creates no outpoint
  the tree's or Core's running set holds; where BIP30 is enforced only
  `NoTxidCollision` is assumed.
- `BlockConnects.txid_new_of_spentStaysSpent`,
  `BlockConnects.spentStaysSpent_successor`: over a state satisfying the
  invariant, no non-coinbase transaction repeats a txid of the history or of
  its block, and the invariant passes to the next state.
- `ValidChain.coinbaseNewOrOverwrites`, `ValidChain.spentStaysSpent`: below
  the limit, every block meets the coinbase condition and every state
  satisfies the invariant.
- `ValidChain.coreFresh`, `ValidChain.coreFresh_mainnet`: on a valid chain
  under the two hypotheses, no non-coinbase transaction of any block creates
  an outpoint Core's running set holds after its spends, so Core's `AddCoin`
  never throws.
- `ValidChain.createsNoUnspent`, `ValidChain.fresh`,
  `ValidChain.fresh_mainnet`: every block whose coinbase does not repeat an
  earlier coinbase satisfies the BIP30 condition and has fresh created
  outpoints.
- `preBip34CoinbaseRepeatsUnspent_of_bip34Height_le_one`: when the BIP34
  height is at most 1, as on testnet4, signet and regtest, the pre-BIP34
  hypothesis has no case and holds for every list of blocks.
- `ValidChain.coreFresh_of_bip34Height_le_one`,
  `ValidChain.createsNoUnspent_of_bip34Height_le_one`,
  `ValidChain.fresh_of_bip34Height_le_one`: for such parameters the
  freshness results need only `NoTxidCollision`; `Networks/ValidChain.lean`
  states them for testnet4, signet and regtest, and for testnet3 under both
  hypotheses.

Why it matters: Core's `AddCoin` throws when a non-coinbase transaction
recreates an unspent outpoint, and the tree's running set and Core's part
exactly when an outpoint is recreated while unspent. These results say when
that never happens on a valid chain, and state exactly what is assumed: no
collision among the chain's transactions, and the pre-BIP34 coinbase
history of mainnet. On the networks with BIP34 from height 1, only the
first.

## Repeats of pre-BIP34 coinbases

`PreBip34CoinbaseRepeats.lean` derives `PreBip34CoinbaseRepeatsUnspent`
from one theorem and four named statements about the chain's coinbases.
The theorem is Core's argument at [`validation.cpp` lines
2512–2557](https://github.com/bitcoin/bitcoin/blob/v28.0/src/validation.cpp#L2512-L2557):
from the BIP34 height a coinbase begins with the push of its own height, so
without a collision a coinbase there can repeat an earlier one only if the
earlier scriptSig begins with the same push. A repeat of a coinbase from
below the BIP34 height is then either wholly below it, or at the height the
earlier coinbase indicates.

The four statements, with mainnet's lists:

- `PreBip34RepeatPairs` with `mainnetPreBip34Repeats`: the only repeats
  wholly below the BIP34 height are 91,722/91,880 and 91,812/91,842.
  Assumed; checking it needs every coinbase txid below 227,931.
- `RepeatPairsUnspent`: at those pairs the repeat recreates only unspent
  outpoints where its output is spendable. Assumed, as Core's comment at lines 2507–2511 states; checking
  it needs the coin set at 91,842 and 91,880.
- `PreBip34Indications` with `mainnetPreBip34Indications`: the only
  coinbase below the BIP34 height that indicates a height in [227,931,
  1,983,702) is block 176,684's, of 490,897. Assumed; it is the result of
  the exhaustive search Core's comment reports, and checking it needs every
  coinbase scriptSig below 227,931.
- `IndicatedCoinbasesDiffer`: blocks 176,684 and 490,897 have coinbases
  with different txids. Checked on the real blocks.

`Tests/PreBip34Coinbases.lean` fetches the blocks by pinned hash and checks
that 91,880 and 91,842 repeat the coinbases of 91,722 and 91,812, that
176,684 indicates 490,897 and 490,897's coinbase differs from it, and that
209,920 indicates 209,921 (the lowest indicated height, below the BIP34
height) and 209,921's coinbase differs from it.

Checked claims:

- `ValidChain.coinbaseHeightPrefix_prefix_of_repeat`: on a valid chain
  without collisions, if a coinbase at or above the BIP34 height has the
  txid of another block's coinbase, that block's first scriptSig begins
  with the push of the later height.
- `ValidChain.preBip34CoinbaseRepeatsUnspent`: the four statements and no
  collision give `PreBip34CoinbaseRepeatsUnspent`.
- `ValidChain.coreFresh_mainnet_of_preBip34Data`,
  `ValidChain.fresh_mainnet_of_preBip34Data`: the mainnet freshness results
  under the mainnet data facts.

Why it matters: the freshness results the fork-choice stack leans on no
longer assume an open-ended claim about which blocks repeat a coinbase. What
is left is a fixed list of facts: two about the 227,930 coinbases below the
BIP34 height, which one scan of those blocks could discharge, and one about
whether the coinbase outputs of 91,722 and 91,812 were still unspent when
repeated, which needs the transactions between each pair or the coin set.
The next section removes the 91,812/91,842 half of the last one.

## Coinbase maturity and the repeat at 91,842

`CoinbaseMaturityRepeats.lean` proves that a coinbase's spendable outputs
stay in Core's coin set for `coinbaseMaturity` (100) blocks on any valid
chain without collisions. A transaction that is not coinbase-shaped may
spend a coinbase coin only once it is 100 blocks deep, a coinbase-shaped
transaction spends only the null outpoint (whose index no real coinbase
output has, since a coinbase is at most 1,000,000 bytes stripped), and a
transaction that recreates the outpoint has the same txid, so the same body,
so it is itself a coinbase and writes a coinbase coin from a later height.
Block 91,842 is 30 blocks after 91,812, so `RepeatPairsUnspent` at that
pair follows from the theorem.

`RepeatPairsUnspent`, `PreBip34CoinbaseRepeatsUnspent` and
`CoinbaseNewOrOverwrites` ask only for the outpoints the repeating coinbase
creates with a spendable scriptPubKey. Core's `AddCoin` never inserts an
output whose scriptPubKey is unspendable (`OP_RETURN` first, or longer than
10,000 bytes), so an earlier form over every created outpoint was false at
any repeat of a coinbase with such an output, a repeat BIP30 accepts, and
needed a separate hypothesis that block 91,812's coinbase outputs are all
spendable. `Tests/PreBip34Coinbases.lean` checks the finding on a
hand-built coinbase, and checks that the coinbases of 91,722 and 91,812
have no unspendable output, so on mainnet the restriction exempts nothing.

What remains assumed on mainnet after this module: `RepeatPairsUnspent` for
91,722/91,880 alone (158 blocks apart, beyond maturity), and, unchanged,
`PreBip34RepeatPairs`, `PreBip34Indications`, `IndicatedCoinbasesDiffer`
(checked on the real blocks by a test, not proved) and `NoTxidCollision`.

Checked claims:

- `UtxoSet.lookup_create_cases`: a coin the set holds after creating keyed
  coins was held there before or is listed at that outpoint.
- `ValidChain.coinbase_creates_mem_of_le_maturity`: on a valid chain without
  collisions, each output of block `m`'s coinbase with a spendable
  scriptPubKey is in the coin set before every block `n` with
  `m < n ≤ m + 100`.
- `ValidChain.repeat_creates_mem_of_le_maturity`: when block `n`'s coinbase
  has the txid of block `m`'s and `n ≤ m + 100`, every outpoint block `n`'s
  coinbase creates with a spendable output is in the coin set before it.
- `ValidChain.preBip34CoinbaseRepeatsUnspent_of_maturity`: the data facts
  give `PreBip34CoinbaseRepeatsUnspent` with `RepeatPairsUnspent` only at
  the listed pairs more than 100 blocks apart.
- `ValidChain.coreFresh_mainnet_of_preBip34DataMaturity`,
  `ValidChain.fresh_mainnet_of_preBip34DataMaturity`: the mainnet freshness
  results with `RepeatPairsUnspent` assumed only for 91,722/91,880.

Why it matters: the freshness results under the fork-choice stack now rest
on one fact about coin history, at 91,722/91,880, instead of two. The other
pair is discharged by a consensus rule.

## Connecting a block on a hash-map coin set

`ConnectBlockFast.lean` runs `connectBlockVerdict` on a `FastChainState`,
whose coin set is the hash map `CoinMap`. `fastConnectBlockVerdict`
restricts the map to the outpoints the block's transactions spend and
create (`txsCoinKeys`), runs the unchanged rule on that small `Finmap`, and
writes the resulting coins back into the map. The rule reads the coin set
only at those outpoints, so the verdict and the successor state are the
ones the rule gives on the whole set. `connectBlockVerdict`,
`BlockConnects` and `UtxoSet` are unchanged.

Checked claims:

- `connectBlockVerdict_find?_congr`: two states with the same headers whose
  coin sets agree at every spent and created outpoint of the block get the
  same first failing rule; it rests on the congruence lemmas
  `UtxoSet.checkBlockInputsCore_congr`, `UtxoSet.blockSpentCoinsCore?_congr`,
  `createsNoUnspent_congr` and `UtxoSet.lookup_applyTxsCore_congr`.
- `UtxoSet.lookup_applyTxsCore_of_notMem`: applying a block's transactions
  leaves every other outpoint unchanged.
- `fastConnectBlockVerdict_toChainState`, `fastConnectBlock_toChainState`,
  `fastConnectBlocks_toChainState`: mapping the fast result through its
  abstraction gives exactly `connectBlockVerdict`, `connectBlock` and
  `connectBlocks` on the abstraction of the state.
- `FastChainState.toChainState_genesis`: the fast genesis state abstracts
  to `ChainState.genesis`.

`Tests/MainnetFold.lean` folds `fastConnectBlockVerdict` over all 14,131
blocks of its fixture in about 23 seconds; folding `connectBlockVerdict`
directly took about 5 minutes 20 seconds.

Inside one block the rules still thread a `Finmap` through the transactions,
which took tens of seconds for a block of a few thousand transactions.
`BlockCoreViewFast.lean` runs Core's coin lists, input checks and fold over a
`CoinMap` instead, and its `csimp` lemmas make compiled code use those forms;
`TxBody.creates` is also replaced by a form that computes the txid once.

- `UtxoSet.blockSpentCoinsCore?_eq_fast`, `UtxoSet.checkBlockInputsCore_eq_fast`,
  `UtxoSet.applyTxsCore_eq_fast`, `blockInputsCoreRule_eq_fast`,
  `TxBody.creates_eq_createsFast`: each specification function equals the
  form compiled code runs.
- `CoinMap.toUtxoSet_applyCore`, `CoinMap.toUtxoSet_ofEntries`: Core's action
  on the map and the map built from a `Finmap`'s entries abstract to the
  specification's.

Why it matters: the mainnet fold is the test that every rule agrees with the
chain Core accepted. At linear cost per block it runs on every `lake test`
and can grow to more blocks.
