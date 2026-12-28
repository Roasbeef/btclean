import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData

/-!
# The data object after the hashes

A script check reads the list of spent outputs and the hashes of the transaction from the data
object.

Checked claims:

* `HashedData` states what a script check reads from the object.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)

/-- The object at `d` has the hashes of `tx` and the outputs `coins` in a block at `b`. -/
structure HashedData (p : Permissions) (H : Heap (Data p)) (d : Word) (tx : Tx) (coins : List Coin)
    (b : Word) (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  /-- The vector of spent outputs starts at `b`. -/
  first : readLE m (d + 264#64) 8 = b
  /-- The vector has one record of 40 bytes for each coin. -/
  last : readLE m (d + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length)
  /-- The flag for the spent outputs is set. -/
  present : readLE m (d + 288#64) 1 = 1#64
  /-- The records have the scripts in blocks of their own. -/
  spent : OutputsAt p H b outs m
  /-- The scripts are the ones of the coins. -/
  scripts : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  /-- A record starts with the amount. -/
  amounts : ∀ j, ∀ lt : j < coins.length,
    readLE m (b + BitVec.ofNat 64 (40 * j)) 8 = coins[j].output.value.toBitVec
  /-- The hashes for version 0 witness programs. -/
  segwit : UsesSegwit tx coins → SegwitHashes d tx.body m
  /-- The hashes for taproot. -/
  taproot : UsesTaproot tx coins → TaprootHashes d tx.body (coins.map (·.output)) m

end BtcLean.Impl.ISA.RV64.Chain
