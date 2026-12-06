import BtcLean.Consensus.Bip30
import Tests.BlockReward

/-!
  # BIP30

  `#guard`s for `Consensus/Bip30.lean` on hand-built blocks. The mainnet
  duplicate-coinbase blocks (91,722 and 91,842, 91,812 and 91,880) are not in
  the tree, and their headers are needed to reach the repeat exception by
  hash, so the exception is tested with chain parameters whose repeat list
  names a hand-built block. The mainnet cases are missing.

  Every block below has block 170's header. A block at height `h` is given
  `h` previous headers (copies of block 170's header), so that its height is
  their number.

  Cases:
  * a block whose coinbase repeats the coinbase of a block already applied
    fails at mainnet height 100, where BIP30 is enforced; it passes from the
    empty set, and passes once the first coinbase's output has been spent;
  * it passes where its height and hash are in the repeat list, and fails at
    the next height;
  * with the BIP34 height at 50 and the BIP34 hash that of the header at
    height 50, it passes at height 100 (the skip window), fails from the
    limit on, and fails when the header at the BIP34 height has another hash
    or when the chain is not yet that high;
  * spend, then recreate: a transaction spends the unspent output 0 of an
    earlier copy of a later transaction of the same block. The block fails
    BIP30 against the set before the block, while the later transaction's
    outputs are all absent from the running set, so the per-transaction
    condition `creates_do_not_overwrite` holds for it;
  * the value column of Core's `ccoins_add` (`src/test/coins_tests.cpp`
    lines 775-801) for `possible_overwrite = true`: adding a coin over an
    absent, spent or unspent entry leaves the added coin. The rows with
    `possible_overwrite = false` and an unspent entry, where Core throws,
    have no counterpart: `Finmap.insert` replaces. The cache flags are not
    modelled.
-/

namespace Tests.Bip30

open BtcLean BtcLean.Consensus Tests.BlockScripts Tests.BlockReward Tests.ScriptSpend

set_option linter.hashCommand false

/-- `height` previous headers, all block 170's, so that a block checked
against them is at `height`. -/
def previousAt (height : Nat) : Option (List BlockHeader) :=
  block170.map fun block => List.replicate height block.header

/-- The block with block 170's header and one coinbase paying 50 BTC to
`OP_TRUE`. Every copy has the same coinbase, so the same txid. -/
def duplicateBlock : Option Block := do
  let block ← block170
  let coinbase ← coinbasePaying 5_000_000_000
  withTxs block [coinbase]

/-- The set after applying `duplicateBlock` at height 99 to the empty set. -/
def afterFirst : Option UtxoSet :=
  duplicateBlock.map fun block => (∅ : UtxoSet).applyTxs 99 block.txs.val

/-- The BIP30 verdict on `duplicateBlock` at `height` under `p` from
`utxos`. -/
def duplicateVerdict (p : ChainParams) (height : Nat) (utxos : UtxoSet) : Option Bool := do
  let block ← duplicateBlock
  let previous ← previousAt height
  pure ((bip30Rule p).check (previous, utxos, block))

-- The repeated coinbase fails at mainnet height 100, from the set holding
-- the first copy's output; from the empty set it passes.
#guard (afterFirst.bind (duplicateVerdict ChainParams.mainnet 100)) == some false
#guard duplicateVerdict ChainParams.mainnet 100 ∅ == some true

-- Once the first copy's output is spent, recreating it passes.
#guard (do
  let utxos ← afterFirst
  let block ← duplicateBlock
  let coinbase ← block.txs.val[0]?
  duplicateVerdict ChainParams.mainnet 100 (utxos.erase ⟨coinbase.txid, 0⟩)) == some true

/-- Mainnet parameters whose repeat list names `duplicateBlock` at
`height`. -/
def repeatParams (height : Nat) : Option ChainParams :=
  duplicateBlock.map fun block =>
    { ChainParams.mainnet with bip30Repeats := [(height, block.header.hash)] }

-- At the listed height the repeat is exempt; at the next height it is not.
#guard (do
  let p ← repeatParams 100
  let utxos ← afterFirst
  pure (← duplicateVerdict p 100 utxos, ← duplicateVerdict p 101 utxos))
  == some (true, false)

/-- Mainnet parameters with the BIP34 height at 50, the BIP34 hash `hash`,
and the limit `limit`. -/
def bip34Params (hash : Hash256) (limit : Nat) : ChainParams :=
  { ChainParams.mainnet with bip34Height := 50, bip34Hash := hash, bip34ImpliesBip30Limit := limit }

-- On the chain whose header at height 50 is `BIP34Hash`, below the limit,
-- BIP30 is skipped and the repeated coinbase passes; from the limit on it
-- fails again.
#guard (do
  let block ← block170
  let utxos ← afterFirst
  pure (← duplicateVerdict (bip34Params block.header.hash 1983702) 100 utxos,
    ← duplicateVerdict (bip34Params block.header.hash 100) 100 utxos,
    ← duplicateVerdict (bip34Params block.header.hash 101) 100 utxos))
  == some (true, false, true)

-- With another hash at the BIP34 height, or a chain not yet past it, BIP30
-- is enforced.
#guard (do
  let block ← block170
  let utxos ← afterFirst
  pure (← duplicateVerdict (bip34Params 0 1983702) 100 utxos,
    ← duplicateVerdict (bip34Params block.header.hash 1983702) 50 utxos,
    ← duplicateVerdict (bip34Params block.header.hash 1983702) 51 utxos))
  == some (false, false, true)

-- The ancestor lookup reads heights from the genesis end, and the schedule
-- finds no ancestor at or above the block's height.
#guard (do
  let block ← block170
  let previous := [block.header, ChainParams.mainnetGenesis.header]
  let ancestorHash (height : Nat) :=
    (ancestorHeaders previous.length previous height).head?.map BlockHeader.hash
  pure (ancestorHash 0 == some ChainParams.mainnetGenesis.header.hash,
    ancestorHash 1 == some block.header.hash, decide (2 < previous.length)))
  == some (true, true, false)

/-! ## Spend, then recreate -/

/-- The parts of the spend-then-recreate block: the later transaction
spends `fundingOutPoint` into one `OP_TRUE` output of 1,000 satoshis; the
earlier one spends output 0 of the later transaction's txid. The set before
the block holds `fundingOutPoint` and an earlier copy of the later
transaction's output 0. -/
def recreateParts : Option (Block × UtxoSet × Tx × Tx) := do
  let block ← block170
  let coinbase ← coinbasePaying 5_000_000_000
  let later ← opTrueSpend fundingOutPoint 1000
  let earlier ← opTrueSpend ⟨later.txid, 0⟩ 500
  let utxos := fundingUtxos.insert ⟨later.txid, 0⟩
    ⟨⟨1000, ⟨opTrue, by decide⟩⟩, ⟨50, false⟩⟩
  let candidate ← withTxs block [coinbase, earlier, later]
  pure (candidate, utxos, earlier, later)

-- The block fails BIP30 at mainnet height 100; against the running set
-- before the later transaction, none of its outputs is present, so the
-- per-transaction condition holds for it.
#guard (do
  let (candidate, utxos, _, later) ← recreateParts
  let previous ← previousAt 100
  let running := utxos.applyTxs 100 (candidate.txs.val.take 2)
  pure ((bip30Rule ChainParams.mainnet).check (previous, utxos, candidate),
    later.body.creates.all fun entry => (running.lookup entry.1).isNone))
  == some (false, true)

/-! ## The value column of `ccoins_add` -/

/-- A coin of `value` satoshis with an empty script. -/
def valueCoin (value : Nat) : Coin := ⟨⟨UInt64.ofNat value, ⟨[], by decide⟩⟩, ⟨1, false⟩⟩

-- Absent, spent (an absent key here) and unspent entries all hold the added
-- coin after the add, as Core's rows with `possible_overwrite = true`.
#guard ((∅ : UtxoSet).insert fundingOutPoint (valueCoin 300)).lookup fundingOutPoint
  == some (valueCoin 300)
#guard ((((∅ : UtxoSet).insert fundingOutPoint (valueCoin 200)).erase fundingOutPoint).insert
  fundingOutPoint (valueCoin 300)).lookup fundingOutPoint == some (valueCoin 300)
#guard (((∅ : UtxoSet).insert fundingOutPoint (valueCoin 200)).insert fundingOutPoint
  (valueCoin 300)).lookup fundingOutPoint == some (valueCoin 300)

end Tests.Bip30
