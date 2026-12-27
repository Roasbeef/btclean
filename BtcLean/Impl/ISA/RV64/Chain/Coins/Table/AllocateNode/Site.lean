import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolStep
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.Setting

/-!
# The conditions of a new node of a coin cache

`_M_allocate_node` gets the allocator of the table, which holds the address of the pool, and a
pointer to the address of an outpoint.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The ranges that a request for a cell may change: the object, the nodes of the list of
chunks, the unused end and the free cells. -/
def poolIdle (P : Word) (free : List (Word × Nat)) (rest : Word × Nat)
    (links : List (Word × Nat)) : List (Word × Nat) := (P, 200) :: (links ++ rest :: free)

/-- The function is at its entry with the pool at `P` and the outpoint `o` at `a`. -/
structure NodeSite (p : Permissions) (lib : Library) (H : Heap (Data p)) (P a : Word)
    (o : OutPoint) (cells free : List (Word × Nat)) (rest : Word × Nat)
    (links chunks : List (Word × Nat)) (cell : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H cell m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4144#64, 4144)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4144#64) 4144
  /-- The allocator of the table. -/
  owner : Shown p.readable 8 (r 10, 8)
  /-- It is in use. -/
  ownerTaken : H.Owned m (r 10) 8
  /-- It holds the address of the pool. -/
  pool : readLE m (r 10) 8 = P
  /-- The pointer to the address of the outpoint. -/
  arg : Shown p.readable 8 (r 11, 8)
  /-- It is in use. -/
  argTaken : H.Owned m (r 11) 8
  /-- It leads to the outpoint. -/
  key : readLE m (r 11) 8 = a
  /-- The outpoint. -/
  point : OutPointAt p a o m
  /-- It is in use. -/
  pointTaken : H.Owned m a 36
  /-- The pool. -/
  pooled : PoolAt p H P cells free rest links chunks m
  /-- The pool is not on the stack. -/
  stackOff : ∀ f ∈ poolParts P links chunks, Apart (r 2 - 4144#64, 4144) f
  /-- The arguments are not in the pool. -/
  argOff : ∀ f ∈ poolParts P links chunks, Apart (r 11, 8) f
  /-- Neither is the outpoint. -/
  pointOff : ∀ f ∈ poolParts P links chunks, Apart (a, 36) f
  /-- The allocator is not on the stack of the function. -/
  zero : Apart (r 2 - 4144#64, 4144) (r 10, 8)
  /-- Neither is the argument. -/
  one : Apart (r 2 - 4144#64, 4144) (r 11, 8)
  /-- Neither is the outpoint. -/
  two : Apart (r 2 - 4144#64, 4144) (a, 36)
  /-- There is room for a chunk and for a node of the list. -/
  room : ∃ k, H.room m (k + 6)

end BtcLean.Impl.ISA.RV64.Chain
