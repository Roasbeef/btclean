import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashRegs

/-!
# A call of `GetTransactionSigOpCost`

What the caller of the function gives: the transaction, the view of the coins, the
flags, and bounds for the counts that the machine code keeps in 32 bits.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory} {flags : Flags}

/-- The room that the function needs for the witness count of one input. -/
def inputRoom {missing haveCoin : Word} (V : ViewModel missing haveCoin p H) (sig : List UInt8)
    (coin : Coin) (witness : List (List UInt8)) : Nat :=
  V.cost + inputCost coin.output.scriptPubKey.code.val sig witness

/-- The room that the function needs for a transaction. -/
def totalRoom {missing haveCoin : Word} (V : ViewModel missing haveCoin p H) (coins : List Coin)
    (tx : Tx) : Nat :=
  tx.sumOverInputs (hashRoom V) coins + tx.sumOverInputs (inputRoom V) coins

/-- The witness count of one input. -/
def inputTerm (flags : Flags) (sig : List UInt8) (coin : Coin) (witness : List (List UInt8)) :
    Nat :=
  countWitnessSigOps flags sig coin.output.scriptPubKey.code.val witness

/-- A call of `GetTransactionSigOpCost`. The counts of 32 bits have no overflow. -/
structure TotalSite (V : CoinView p H) (lib : Library) (r : Nat → Word) (flags : Flags)
    (tx : Tx) (utxos : UtxoSet) (coins : List Coin) (F : List (Word × Nat)) (m : Memory) :
    Prop where
  /-- The transaction and the view. -/
  site : CostSite V r (r 2 - 65760#64, 65760) tx utxos coins F m
  /-- The flags. -/
  mask : r 12 = flagArgument flags
  /-- Core asserts that the witness rules come with the script hash rules. -/
  both : flags.witness = true → flags.p2sh = true
  /-- The empty witness has its value. -/
  built : Built p lib emptyWitnessGuard m
  /-- The last witness items are not too long. -/
  items : ∀ witness ∈ witnessStacks tx, (witness.getLast?.getD []).length ≤ largeLimit
  /-- Four times the legacy count has 32 bits. -/
  legacy : 4 * tx.legacySigOpCount < 2 ^ 32
  /-- Four times the script hash count has 32 bits. -/
  hash : 4 * tx.payToScriptHashSigOpCount coins < 2 ^ 32
  /-- The witness count has 32 bits. -/
  witness : tx.witnessSigOpCount flags coins < 2 ^ 32
  /-- There is room for the scripts that the function builds. -/
  room : ∃ k, V.room (r 11) m (k + totalRoom V coins tx)

end BtcLean.Impl.ISA.RV64.Chain
