import BtcLean.Script.Spend.ScriptCheck
import BtcLean.Consensus.BlockScripts
import BtcLean.Consensus.BlockSpentCoins
import BtcLean.Consensus.Activation.ScriptFlags
import BtcLean.Block.Block
import BtcLean.Block.BlockHash

/-!
  # The script rule of a block under the block's flags

  `Consensus/BlockScripts.lean` states `ConnectBlock`'s script loop with the
  script judgment as a parameter. Here the judgment is Core's:
  `scriptCheck` under the flags `GetBlockScriptFlags` gives the block
  (`ScriptFlagParams.blockScriptFlags`), computed once from the block's
  height and hash, as `ConnectBlock` does (Bitcoin Core v28.0,
  `src/validation.cpp:2588`). The rule takes the `Block` itself, so the hash
  that selects the flags is the header's own hash and the transactions are
  the block's; only the height and the coins spent by each transaction come
  from outside, as in the generic rule.

  `connectBlockScriptsUtxoRule` takes the UTXO set before the block in place
  of the coin lists and computes them with `UtxoSet.blockSpentCoins?`
  (`Consensus/BlockSpentCoins.lean`), threading the set through the block's
  transactions in order, so a transaction may spend an output of an earlier
  transaction of the same block. A missing coin makes it fail.

  Checked claims:
  * `connectBlockScriptsRule_holds_iff`: the rule holds exactly when there
    is one coin list per transaction and every input of every non-coinbase
    transaction passes `scriptCheck` under the block's flags with that
    transaction's coin list.
  * `mainnet_connectBlockScriptsRule_holds_iff_of_ne`: on mainnet, for a
    block whose hash is neither exception hash, the rule is the generic rule
    under the height's flags.
  * `mainnet_connectBlockScriptsRule_holds_iff_of_segwit_le`: on mainnet,
    from height 481,824 on and outside the exception blocks, the rule is the
    generic rule under every consensus flag.
  * `connectBlockScriptsRule_check_eq_false_of_length_ne`: a non-coinbase
    transaction with at least one input whose coin list has the wrong length
    makes the block fail the rule.
  * `connectBlockScriptsUtxoRule_holds_iff`: the rule over (UTXO set, block)
    holds exactly when the coin lists can be computed from the set and
    `connectBlockScriptsRule` holds on them.
  * `connectBlockScriptsUtxoRule_holds_iff_of_eq_some`: when the coin lists
    computed from the set are `spentCoins`, the rule over (UTXO set, block)
    holds exactly when `connectBlockScriptsRule` holds on `spentCoins`.
  * `connectBlockScriptsUtxoRule_check_eq_false_of_eq_none`: when some coin
    is missing, the rule over (UTXO set, block) fails.
-/

namespace BtcLean.Script

open Consensus

/-- The `ConnectBlock` script rule for a block at `height` under the
parameters `p`, over (coins spent by each transaction, block): the generic
block rule with `scriptCheck` under `p.blockScriptFlags height` at the
header's hash. -/
def connectBlockScriptsRule (p : ScriptFlagParams) (height : Nat) :
    Rule (List (List Coin) × Block) :=
  Rule.ofDecidable fun input =>
    BlockScriptsPass (scriptCheck (p.blockScriptFlags height input.2.header.hash)) input.1
      input.2.txs.val

/-- The rule holds for a block exactly when the coin lists and the block's
transactions have the same length and, for every transaction paired with its
coin list that is not a coinbase, every input index passes `scriptCheck`
under the flags of the block's height and header hash. -/
theorem connectBlockScriptsRule_holds_iff (p : ScriptFlagParams) (height : Nat)
    (spentCoins : List (List Coin)) (block : Block) :
    (connectBlockScriptsRule p height).Holds (spentCoins, block) ↔
      spentCoins.length = block.txs.val.length ∧
        ∀ coins tx, (coins, tx) ∈ spentCoins.zip block.txs.val → ¬ tx.Coinbase →
          ∀ i < tx.body.inputs.val.length,
            scriptCheck (p.blockScriptFlags height block.header.hash) coins i tx = true :=
  blockScriptsRule_holds_iff _ spentCoins block.txs.val

/-- On mainnet, for a block whose header hash is neither exception hash, the
rule holds exactly when the generic block rule holds for its transactions
with `scriptCheck` under the flags of its height. -/
theorem mainnet_connectBlockScriptsRule_holds_iff_of_ne (height : Nat)
    (spentCoins : List (List Coin)) {block : Block}
    (h₁ : block.header.hash ≠ ScriptFlagParams.bip16ExceptionHash)
    (h₂ : block.header.hash ≠ ScriptFlagParams.taprootExceptionHash) :
    (connectBlockScriptsRule ScriptFlagParams.mainnet height).Holds (spentCoins, block) ↔
      (blockScriptsRule (scriptCheck (ScriptFlagParams.mainnet.heightFlags height))).Holds
        (spentCoins, block.txs.val) := by
  change BlockScriptsPass _ _ _ ↔ BlockScriptsPass _ _ _
  rw [ScriptFlagParams.mainnet_blockScriptFlags_of_ne height h₁ h₂]

/-- On mainnet, for a block at height 481,824 or later whose header hash is
neither exception hash, the rule holds exactly when the generic block rule
holds for its transactions with `scriptCheck` under every consensus flag. -/
theorem mainnet_connectBlockScriptsRule_holds_iff_of_segwit_le {height : Nat}
    (spentCoins : List (List Coin)) {block : Block} (h : 481824 ≤ height)
    (h₁ : block.header.hash ≠ ScriptFlagParams.bip16ExceptionHash)
    (h₂ : block.header.hash ≠ ScriptFlagParams.taprootExceptionHash) :
    (connectBlockScriptsRule ScriptFlagParams.mainnet height).Holds (spentCoins, block) ↔
      (blockScriptsRule (scriptCheck Flags.all)).Holds (spentCoins, block.txs.val) := by
  rw [mainnet_connectBlockScriptsRule_holds_iff_of_ne height spentCoins h₁ h₂,
    ScriptFlagParams.mainnet_heightFlags_of_segwit_le h]

/-- If a transaction of the block that is not a coinbase and has at least
one input is paired with a coin list whose length is not its input count,
the block fails the rule. -/
theorem connectBlockScriptsRule_check_eq_false_of_length_ne (p : ScriptFlagParams)
    (height : Nat) {spentCoins : List (List Coin)} {block : Block} {coins : List Coin} {tx : Tx}
    (hmem : (coins, tx) ∈ spentCoins.zip block.txs.val) (hcoinbase : ¬ tx.Coinbase)
    (hlen : coins.length ≠ tx.body.inputs.val.length) (hinputs : 0 < tx.body.inputs.val.length) :
    (connectBlockScriptsRule p height).check (spentCoins, block) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (connectBlockScriptsRule p height).check_iff, connectBlockScriptsRule_holds_iff]
  rintro ⟨-, hall⟩
  have pass := hall coins tx hmem hcoinbase 0 hinputs
  rw [scriptCheck_of_length_ne _ hlen] at pass
  exact Bool.false_ne_true pass

/-- The `ConnectBlock` script rule for a block at `height` under the
parameters `p`, over (UTXO set before the block, block): the coins each
transaction spends are computed from the set with
`UtxoSet.blockSpentCoins?`, the rule fails when that computation does, and
otherwise the requirement is that of `connectBlockScriptsRule` on those
coins. -/
def connectBlockScriptsUtxoRule (p : ScriptFlagParams) (height : Nat) :
    Rule (UtxoSet × Block) :=
  Rule.ofDecidable fun input =>
    ∃ spentCoins ∈ input.1.blockSpentCoins? height input.2.txs.val,
      BlockScriptsPass (scriptCheck (p.blockScriptFlags height input.2.header.hash)) spentCoins
        input.2.txs.val

/-- The rule over (UTXO set, block) holds exactly when the coin lists
computed from the set are some `spentCoins` on which
`connectBlockScriptsRule` holds. -/
theorem connectBlockScriptsUtxoRule_holds_iff (p : ScriptFlagParams) (height : Nat)
    (utxos : UtxoSet) (block : Block) :
    (connectBlockScriptsUtxoRule p height).Holds (utxos, block) ↔
      ∃ spentCoins, utxos.blockSpentCoins? height block.txs.val = some spentCoins ∧
        (connectBlockScriptsRule p height).Holds (spentCoins, block) :=
  Iff.rfl

/-- When the coin lists computed from the set are `spentCoins`, the rule
over (UTXO set, block) holds exactly when `connectBlockScriptsRule` holds on
`spentCoins` and the block. -/
theorem connectBlockScriptsUtxoRule_holds_iff_of_eq_some (p : ScriptFlagParams)
    (height : Nat) {utxos : UtxoSet} {block : Block} {spentCoins : List (List Coin)}
    (h : utxos.blockSpentCoins? height block.txs.val = some spentCoins) :
    (connectBlockScriptsUtxoRule p height).Holds (utxos, block) ↔
      (connectBlockScriptsRule p height).Holds (spentCoins, block) := by
  rw [connectBlockScriptsUtxoRule_holds_iff, h]
  simp

/-- When the coin lists cannot be computed from the set, because some
transaction that is not a coinbase has an input whose outpoint is missing
from the set as updated by the transactions before it, the rule over (UTXO
set, block) fails. -/
theorem connectBlockScriptsUtxoRule_check_eq_false_of_eq_none (p : ScriptFlagParams)
    (height : Nat) {utxos : UtxoSet} {block : Block}
    (h : utxos.blockSpentCoins? height block.txs.val = none) :
    (connectBlockScriptsUtxoRule p height).check (utxos, block) = false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne, (connectBlockScriptsUtxoRule p height).check_iff,
    connectBlockScriptsUtxoRule_holds_iff, h]
  simp

end BtcLean.Script
