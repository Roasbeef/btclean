import BtcLean.Impl.ISA.RV64.Chain.CoinLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.HashIn
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps

/-!
  # Coins that nobody has to look up

  The simple library has no coins. It knows which blocks the database has, and which of them
  checkConnectBlock accepts. A pointer to a block is an address with the hash of the block 16
  bytes behind it. A block node has its hash there, too, so the node can stand for the block.

  Checked claims:
  * `ledger_blocks`: the state of the coins depends on the inputs only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus
open Go Wide

/-- The blocks and the verdicts that the simple library knows. -/
structure Ledger where
  /-- The parameters of the proof of work. -/
  pow : PowParams
  /-- The parameters of the network. -/
  params : ChainParams
  /-- The database has this block for the hash. -/
  stored : Hash256 → Option BtcLean.Block
  /-- The function checkConnectBlock accepts the block. -/
  right : BtcLean.Block → Prop

variable {S : Given} {m m' : Memory} {b : Word} {D : Ledger} {cs cs' : List (Word × Nat)}
  {c c' : CoinState}

/-- The simple functions for the coins. The bound `count` is larger than the number of blocks. -/
def ledger (D : Ledger) : CoinView where
  Part := Empty
  code := nofun
  pow := D.pow
  params := D.params
  accepts _ B := D.right B
  exist _ _ := True
  holds S _ _ _ c := c.stored = D.stored ∧ c.chain.length < c.count ∧ ∀ x B n, c.blocks x B n →
    D.stored B.header.hash = some B ∧ HashIn S (x + 16#64) B.header.hash
  empty _ _ _ := True
  cost n := 8 * (n + 1)
  deep := 0

/-- The best chain, the blocks and the count may change like this. -/
theorem ledger_blocks (held : (ledger D).holds S m b cs c) (stored : c'.stored = c.stored)
    (few : c'.chain.length < c'.count) (blocks : ∀ x B n, c'.blocks x B n → c.blocks x B n) :
    (ledger D).holds S m' b cs' c' :=
  ⟨stored.trans held.1, few, fun x B n one => held.2.2 x B n (blocks x B n one)⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
