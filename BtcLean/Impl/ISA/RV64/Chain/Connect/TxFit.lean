import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.UpdateCoins.Site
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalSite

/-!
# The sizes of a transaction that has passed the first checks

`CheckBlock` limits the size of the block and calls `CheckTransaction` for each transaction. So the
numbers of a transaction are far below the limits of the machine words. The loop of `ConnectBlock`
needs these facts. They do not depend on the coins.

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.ISA.Symbolic
open BtcLean.Script (Flags)

/-- The transaction has passed `CheckTransaction`, and it is part of a block of a legal size. -/
structure TxFit (tx : Tx) : Prop where
  /-- There is an input. -/
  some : 0 < tx.body.inputs.val.length
  /-- The coins of the inputs fit into one block of the allocator. -/
  many : 48 * tx.body.inputs.val.length ≤ largeLimit
  /-- The number of outputs has 31 bits. -/
  count : tx.body.outputs.val.length < 2 ^ 31
  /-- The scripts of the outputs are not larger than a block. -/
  short : ∀ x ∈ tx.body.outputs.val, x.scriptPubKey.code.val.length ≤ scriptLimit
  /-- No amount is the mark of a spent coin. -/
  amounts : ∀ x ∈ tx.body.outputs.val, x.value.toBitVec ≠ spentValue
  /-- No input occurs twice. -/
  once : tx.body.spends.Nodup
  /-- The sum of the outputs is in range. -/
  outputs : tx.valueOut ≤ Consensus.maxMoney
  /-- The scripts of the inputs are not too long. -/
  sigs : ∀ input ∈ tx.body.inputs.val, input.scriptSig.code.val.length ≤ largeLimit
  /-- The last witness items are not too long. -/
  items : ∀ witness ∈ witnessStacks tx, (witness.getLast?.getD []).length ≤ largeLimit
  /-- Four times the legacy count has 32 bits. -/
  legacy : 4 * tx.legacySigOpCount < 2 ^ 32
  /-- Four times the script hash count has 32 bits, for any coins. -/
  hash : ∀ coins : List Coin, 4 * tx.payToScriptHashSigOpCount coins < 2 ^ 32
  /-- The witness count has 32 bits, for any coins. -/
  witness : ∀ (flags : Flags) (coins : List Coin), tx.witnessSigOpCount flags coins < 2 ^ 32

end BtcLean.Impl.ISA.RV64.Chain
