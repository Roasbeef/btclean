import BtcLean.Impl.ISA.RV64.Chain.CoinLibrary
import BtcLean.Impl.ISA.RV64.Chain.Model.HashIn
import BtcLean.Impl.ISA.RV64.Chain.Model.IndexMaps

/-!
  # Coins that nobody has to look up

  The simple library has no coins. It knows all blocks that the database can have, and which of
  them checkConnectBlock accepts. It has to find the hash of a block for each pointer. A block
  from the database gets the address of its node plus one, because the node has the hash. All
  other blocks have even addresses. The library works with one such block at a time, and the
  hash of this block is at a fixed place.

  Checked claims:
  * `ledger_blocks`: the state of the coins depends on the inputs only.
  * `Ledger.hashOf_node`: the library finds the hash of a block from the database.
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
  /-- The database has no other block than this one for the hash. -/
  stored : Hash256 → Option BtcLean.Block
  /-- The function checkConnectBlock accepts the block. -/
  right : BtcLean.Block → Prop
  /-- The address of the hash of the block that is not from the database. -/
  place : Word

/-- The address of the hash of the block at `x`. -/
def Ledger.hashOf (D : Ledger) (x : Word) : Word :=
  if x.toNat % 2 = 1 then x + 15#64 else D.place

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
  holds S _ _ _ c := (∀ h B, c.stored h = some B → D.stored h = some B) ∧
    c.chain.length < c.count ∧ ∀ x B n, c.blocks x B n →
      D.stored B.header.hash = some B ∧ HashIn S (D.hashOf x) B.header.hash
  empty _ _ _ := True
  cost n := 8 * (n + 1)
  deep := 0

/-- The best chain, the blocks and the count may change like this. -/
theorem ledger_blocks (held : (ledger D).holds S m b cs c) (stored : c'.stored = c.stored)
    (few : c'.chain.length < c'.count) (blocks : ∀ x B n, c'.blocks x B n → c.blocks x B n) :
    (ledger D).holds S m' b cs' c' :=
  ⟨stored ▸ held.1, few, fun x B n one => held.2.2 x B n (blocks x B n one)⟩

/-- A block from the database has the address of its node plus one. -/
theorem Ledger.hashOf_node {n : Word} (even : n.toNat % 8 = 0) :
    D.hashOf (n + 1#64) = n + 16#64 := by
  rw [hashOf, ite_eq_left (by bv_omega), BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.Chain.Model
