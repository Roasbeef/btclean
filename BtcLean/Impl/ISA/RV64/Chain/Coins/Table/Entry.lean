import BtcLean.Impl.ISA.RV64.Chain.Coins.TempCoin

/-!
# An entry of a coin cache

A coin cache keeps its entries in the nodes of a hash table. An entry stands for a coin, or
for the fact that a coin is spent. This module has the entries without the memory.

Checked claims:

* `Entry.block_mem`: the script of an entry has at most one block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)

/-- An entry of a coin cache. -/
structure Entry where
  /-- The address of the node. -/
  node : Word
  /-- The outpoint. -/
  key : OutPoint
  /-- The coin, or nothing for a spent coin. -/
  coin : Option Coin
  /-- The place of the bytes of the script. -/
  place : Word
  /-- The parent cache does not have this value yet. -/
  dirty : Bool
  /-- The parent cache has no coin for the outpoint. -/
  fresh : Bool
  /-- Another function works on the coin object for now. Then the entry has no coin, and nothing
  is known about the object. -/
  lent : Bool

/-- The memory of the node. -/
abbrev Entry.range (e : Entry) : Word × Nat := (e.node, 120)

/-- The block of the script. -/
def Entry.blocks (e : Entry) : List (Word × Nat) :=
  match e.coin with
  | none => []
  | some coin => coinBlock e.place coin

/-- The byte with the flags. -/
def Entry.flags (e : Entry) : Word :=
  (if e.dirty then 1#64 else 0#64) + if e.fresh then 2#64 else 0#64

/-- The ranges of an entry apart from the pointers of the lists. -/
def Entry.body (e : Entry) : List (Word × Nat) :=
  (e.node + 8#64, 40) :: (e.node + 64#64, 56) :: e.blocks

variable {e : Entry} {b : Word × Nat}

/-- The only block. -/
theorem Entry.block_mem (mem : b ∈ e.blocks) :
    ∃ coin, e.coin = some coin ∧ 28 < coin.output.scriptPubKey.code.val.length ∧
      b = (e.place, coin.output.scriptPubKey.code.val.length) := by
  unfold blocks at mem
  split at mem
  · simp at mem
  · rename_i coin eq
    exact ⟨coin, eq, mem_block.mp mem⟩

end BtcLean.Impl.ISA.RV64.Chain
