import BtcLean.Consensus.BlockUnspendable
import Tests.BlockReward

/-!
  # Unspendable outputs

  `#guard`s for `Chainstate/Unspendable.lean`,
  `Script/Spend/Unspendable.lean` and `Consensus/BlockUnspendable.lean`.

  Cases:
  * Core's `coins_tests.cpp` simulation (`src/test/coins_tests.cpp` lines
    184-192): a scriptPubKey of 1 to 64 `OP_RETURN` bytes is unspendable,
    and a scriptPubKey of 0 to 63 zero bytes is not; adding an unspendable
    coin with Core's action leaves the outpoint empty;
  * the boundary cases of `IsUnspendable`: the empty script, `0x00 0x6a`,
    10,000 bytes and 10,001 bytes;
  * a transaction with an `OP_RETURN` output and an `OP_TRUE` output: the
    tree's action holds both, Core's action only the second, and the two
    sets are related at both outpoints;
  * a spend of an `OP_RETURN` coin and of a 10,001-byte coin fails
    `scriptCheck` under every consensus flag and under none, while the same
    spend of an `OP_TRUE` coin passes, and so does a spend of a 10,000-byte
    script that one more byte makes fail;
  * a block whose second transaction spends the first's `OP_RETURN` output:
    the tree's set finds the coin and the script rule rejects the spend;
    Core's set has no coin there.
-/

namespace Tests.Unspendable

open BtcLean BtcLean.Consensus BtcLean.Script Tests.BlockScripts Tests.BlockReward
open Tests.ScriptSpend

set_option linter.hashCommand false

/-- The script with the given bytes, or the empty script if they are too
many for a `CountedList`. -/
def scriptOf (bytes : List UInt8) : Script :=
  match Serialize.CountedList.ofList? bytes with
  | some code => ⟨code⟩
  | none => ⟨⟨[], by decide⟩⟩

-- Core's simulation: 1 to 64 `OP_RETURN` bytes are unspendable, 0 to 63
-- zero bytes are not.
#guard (List.range 64).all fun n => (scriptOf (List.replicate (n + 1) 0x6a)).isUnspendable
#guard (List.range 64).all fun n => !(scriptOf (List.replicate n 0x00)).isUnspendable

-- The boundary cases.
#guard !(scriptOf []).isUnspendable
#guard !(scriptOf [0x00, 0x6a]).isUnspendable
#guard !(scriptOf (List.replicate 10000 0x00)).isUnspendable
#guard (scriptOf (List.replicate 10001 0x00)).isUnspendable

/-- A transaction spending `fundingOutPoint` into an `OP_RETURN` output
(output 0) and an `OP_TRUE` output (output 1). -/
def opReturnTx : Option Tx :=
  decodeTxExact (serializeTx 1 [(Serialize.Codec.encode fundingOutPoint, [], 0xffffffff)]
    (le 8 0 ++ prefixed [0x6a, 0x01, 0x00] ++ le 8 40000 ++ prefixed opTrue) 2 [[]] 0)

-- Adding an unspendable coin with Core's action leaves the outpoint empty;
-- the tree's action adds it. At both outputs the sets are related.
#guard (opReturnTx.map fun tx =>
  let core := fundingUtxos.applyCore ⟨170, false⟩ tx.body
  let tree := fundingUtxos.apply ⟨170, false⟩ tx.body
  let o₀ : OutPoint := ⟨tx.txid, 0⟩
  let o₁ : OutPoint := ⟨tx.txid, 1⟩
  ((core.lookup o₀).isNone, (tree.lookup o₀).isSome, (core.lookup o₁).isSome,
    [o₀, o₁, fundingOutPoint].all fun o =>
      core.lookup o == (tree.lookup o).filter Coin.isSpendable))
  == some (true, true, true, true)

/-- The verdict of `scriptCheck flags` on a one-input spend, with an empty
scriptSig, of a coin with scriptPubKey `script`. -/
def spendVerdictOf (flags : Flags) (script : List UInt8) : Option Bool := do
  let spend ← opTrueSpend fundingOutPoint 1000
  pure (scriptCheck flags [⟨⟨5000, (scriptOf script)⟩, ⟨1, false⟩⟩] 0 spend)

-- Spending an unspendable coin fails under every flag set; the same spend of
-- an `OP_TRUE` coin passes.
#guard spendVerdictOf Flags.all [0x6a] == some false
#guard spendVerdictOf Flags.none [0x6a] == some false
#guard spendVerdictOf Flags.all [0x6a, 0x51] == some false
#guard spendVerdictOf Flags.all (List.replicate 10001 0x51) == some false
#guard spendVerdictOf Flags.none (List.replicate 10001 0x51) == some false
#guard spendVerdictOf Flags.all opTrue == some true

/-- A spendable 10,000-byte script: 19 pushes of 520 bytes each dropped, 43
`OP_0`s, and `OP_1`. -/
def longSpendable : List UInt8 :=
  (List.replicate 19 ([0x4d, 0x08, 0x02] ++ List.replicate 520 0 ++ [0x75])).flatten
    ++ List.replicate 43 0x00 ++ [0x51]

#guard longSpendable.length == 10000
#guard spendVerdictOf Flags.none longSpendable == some true
#guard spendVerdictOf Flags.none (0x00 :: longSpendable) == some false

/-! ## A block spending an `OP_RETURN` output -/

/-- The block of block 170's header, a coinbase, `opReturnTx`, and a
transaction spending `opReturnTx`'s output 0. -/
def spendOpReturnBlock : Option (Block × Tx) := do
  let block ← block170
  let coinbase ← coinbasePaying 0
  let tx ← opReturnTx
  let spend ← opTrueSpend ⟨tx.txid, 0⟩ 0
  let candidate ← withTxs block [coinbase, tx, spend]
  pure (candidate, tx)

-- The tree's set finds the `OP_RETURN` coin and the script rule on the
-- tree's coin lists rejects the block; Core's fold has no coin at that
-- outpoint.
#guard (spendOpReturnBlock.map fun (block, tx) =>
  ((fundingUtxos.blockSpentCoins? 170 block.txs.val).isSome,
    (fundingUtxos.blockSpentCoins? 170 block.txs.val).any fun spentCoins =>
      (connectBlockScriptsRule ScriptFlagParams.mainnet 170).check (spentCoins, block),
    ((fundingUtxos.applyTxsCore 170 (block.txs.val.take 2)).lookup ⟨tx.txid, 0⟩).isNone))
  == some (true, false, true)

end Tests.Unspendable
