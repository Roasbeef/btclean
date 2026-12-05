# BtcLean/Chainstate

The UTXO set and the uniform action a transaction performs on it — the
*machine* that consensus rules will be stated over, kept strictly free of the
rules themselves. `UtxoSet` is the finite map from `OutPoint` to `Coin`
(Mathlib `Finmap` as the spec representation; efficiency is a later `Impl/`
transport). A `Coin` is the `TxOut` plus its `Provenance` — creation height
and coinbase-position flag, the metadata spend-time guards need and the
spending transaction cannot carry; coinbase-ness is positional, so the block
layer supplies the flag. `UtxoSet.apply` erases what a transaction spends and
inserts what it creates, keyed by txid and output index — one total,
guard-free function for every transaction, coinbase included (its
null-outpoint erase is vacuous), over `TxBody` because witnesses never touch
the UTXO set. `totalValue` sums in `Nat`: `UInt64` sums wrap, and the bound
that would prevent it is a guard, which this layer does not have.

Checked claims:

- `UtxoSet.lookup_apply_of_mem_creates` / `UtxoSet.lookup_apply_output`:
  after applying a transaction (at most 2³² outputs, the `vout` width),
  lookup at a created outpoint finds exactly that output as a coin — output
  `i` sits at the outpoint keyed by the txid and `i`, stamped with the
  supplied provenance (`TxBody.creates` is a function of the transaction
  alone; provenance is context, stamped on at `apply`).
- `UtxoSet.lookup_apply_of_mem_spends`: lookup at a spent outpoint the
  transaction does not re-create returns `none`.
- `UtxoSet.lookup_apply_of_notMem`: lookup at an outpoint the transaction
  neither spends nor creates is untouched.
- `UtxoSet.totalValue_apply`: the accounting identity, subtraction-free in
  `Nat` — total value after applying, plus the values spent, equals total
  value before, plus the values created. Its hypotheses (distinct, present
  spends; created keys fresh; the 2³² output bound) are exactly what the
  transaction premises of block-extension validity supply.
- Beneath these, the primitive characterizations
  (`UtxoSet.lookup_spend_of_mem` / `of_notMem`, `UtxoSet.lookup_create_of_mem`,
  `UtxoSet.totalValue_spend`, `UtxoSet.totalValue_create`),
  `UtxoSet.spend_perm` (order-freedom within a transaction is a theorem of
  the machine, not a type-level restatement), and `Finmap.insert_erase` in
  `Ext/`.

Why it matters: this is the validity layer's foundation. Consensus validity
is stateful — a chain is valid when folding its blocks through the state
succeeds — and the action/guard split made here is what keeps that layer
honest: every transaction, coinbase included, *acts* identically; only the
*guards* differ, and they land as explicitly stated rules in a dedicated
consensus layer. The accounting identity is the engine of the coming monetary
theorems: under the block-level delta invariant (`totalValue` grows by at
most the subsidy) it folds directly into the supply limit.

## Value bounds without freshness

`ValueBound.lean` proves the upper bounds on `totalValue` that hold without
the freshness and presence hypotheses of the accounting identity.
`Finmap.insert` replaces an occupied key's coin, so an insert adds at most
the inserted value; erasing an absent outpoint changes nothing, and the
value held there is zero.

Checked claims:

- `UtxoSet.totalValue_insert_le`, `UtxoSet.totalValue_create_le`: inserting
  coins, at fresh or occupied keys, adds at most their values to the total.
- `UtxoSet.totalValue_spend_of_nodup`: spending distinct outpoints, present
  or not, removes exactly the values held at them.
- `UtxoSet.totalValue_apply_le`: for a transaction with distinct spent
  outpoints, the total after applying it plus the values held at its spent
  outpoints is at most the old total plus its output values.

Why it matters: the supply bound in `Consensus/BlockReward.lean` uses these,
so it does not depend on BIP30, which Core does not enforce at every height.

## Unspendable outputs

`Unspendable.lean` adds Core's action `UtxoSet.applyCore`, which, like
`CCoinsViewCache::AddCoin` ([Bitcoin Core v28.0, `coins.cpp` line
72](https://github.com/bitcoin/bitcoin/blob/v28.0/src/coins.cpp#L72)),
never inserts an output whose scriptPubKey `IsUnspendable()`: nonempty
with first byte `OP_RETURN`, or longer than 10,000 bytes
([`script.h` lines
560–563](https://github.com/bitcoin/bitcoin/blob/v28.0/src/script/script.h#L560-L563)).
`UtxoSet.apply` is unchanged. `UtxoSet.FilteredOf core tree` says `core`
is `tree` with the coins of unspendable scriptPubKey removed.

Checked claims:

- `Script.isUnspendable_iff`: the predicate is Core's.
- `UtxoSet.filteredOf_empty`, `UtxoSet.FilteredOf.spend`,
  `UtxoSet.FilteredOf.apply`: the relation holds for the empty sets and is
  preserved by spends and by a transaction whose created outpoints are
  distinct and fresh after its spends.
- `UtxoSet.FilteredOf.lookup_of_spendable`,
  `UtxoSet.FilteredOf.lookup_of_unspendable`: in related sets lookups agree
  at spendable coins, and Core's set is empty where the tree's coin is
  unspendable.

Why it matters: the composed block rule can use either set; the script
layer shows the difference never changes a verdict.

## Locality and the hash-map coin set

`Locality.lean` proves that Core's action `UtxoSet.applyCore` reads and
writes the coin set only at the outpoints a transaction spends and creates:
two sets that agree at an outpoint still agree there after the same
transaction, and the action leaves every other outpoint unchanged.
`CoinMap.lean` adds `CoinMap`, a `Std.HashMap` from outpoints to coins, with
its abstraction `CoinMap.toUtxoSet` to the `Finmap` coin set, the
restriction of a map to a list of outpoints, and the write-back of a small
set's values at those outpoints. `UtxoSet` itself is unchanged.

Checked claims:

- `UtxoSet.lookup_applyCore_congr`, `UtxoSet.lookup_spend_congr`,
  `UtxoSet.lookup_create_congr`: the action, a spend and a creation preserve
  agreement of two sets at any outpoint.
- `UtxoSet.lookup_applyCore_of_notMem`: the action does not change the coin
  at an outpoint it neither spends nor creates.
- `CoinMap.lookup_toUtxoSet`, `CoinMap.toUtxoSet_empty`: the abstraction
  looks up what the hash map holds, and sends the empty map to the empty
  set.
- `CoinMap.lookup_restrict`, `CoinMap.getElem?_writeBack`: the restriction
  holds the map's coin at the listed outpoints and nothing else; the
  write-back takes the small set's value at the listed outpoints and keeps
  the map's elsewhere.

Why it matters: a `Finmap` lookup is linear, so folding the block rule over
a long chain costs time quadratic in its length. These lemmas let the
consensus layer run the rule on a hash map and prove the result equal
(`Consensus/ConnectBlockFast.lean`).
