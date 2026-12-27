import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.TotalSite
import BtcLean.Impl.ISA.X86.Chain.InputSigOps.Site
import BtcLean.Impl.ISA.X86.Chain.SigOpCost.Site

/-!
# A call of `GetTransactionSigOpCost` on x86-64

What the caller of the function gives: the transaction, the view of the coins, the
flags, and bounds for the counts that the machine code keeps in 32 bits.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given flagArgument totalRoom witnessStacks)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of `GetTransactionSigOpCost`. The counts of 32 bits have no overflow. -/
structure TotalSite {p : Permissions} {H : Heap (UserData p)} (V : CoinView p H) (r : Nat → Word)
    (flags : Script.Flags) (tx : Tx) (utxos : UtxoSet) (coins : List Coin)
    (F : List (Word × Nat)) (m : Memory) : Prop where
  /-- The transaction and the view. -/
  site : CostSite V r 65736 tx utxos coins F m
  /-- The flags. -/
  mask : (r 2).setWidth 32 = (flagArgument flags).setWidth 32
  /-- Core asserts that the witness rules come with the script hash rules. -/
  both : flags.witness = true → flags.p2sh = true
  /-- The guard of the empty witness can be read, and nothing writes it again. -/
  given : Given (user p) 1 (emptyWitnessGuard, 1)
  /-- The empty witness has its value. -/
  built : readLE m emptyWitnessGuard 1 = 1#64
  /-- The last witness items are not too long. -/
  items : ∀ witness ∈ witnessStacks tx, (witness.getLast?.getD []).length ≤ largeLimit
  /-- Four times the legacy count has 32 bits. -/
  legacy : 4 * tx.legacySigOpCount < 2 ^ 32
  /-- Four times the script hash count has 32 bits. -/
  hash : 4 * tx.payToScriptHashSigOpCount coins < 2 ^ 32
  /-- The witness count has 32 bits. -/
  witness : tx.witnessSigOpCount flags coins < 2 ^ 32
  /-- There is room for the scripts that the function builds. -/
  room : ∃ k, V.room (r 6) m (k + totalRoom V coins tx)

end BtcLean.Impl.ISA.X86.Chain
