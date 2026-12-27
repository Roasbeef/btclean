import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.ManagerAt
import BtcLean.Impl.ISA.RV64.Chain.HeaderIndexAt
import BtcLean.Impl.ISA.RV64.Chain.StateInvalid

/-!
  # A call of `AcceptBlockHeader` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The requests of a call. The larger array and the new node are part of them. If the header
extends a failed block, the function adds each entry between them to a set. -/
def acceptCost (I : HeaderIndex) : Nat :=
  units (8 * (4 * I.nodes.length + 32)) + I.nodes.length + 64

/-- The stack of the function and of the functions that it calls. -/
abbrev stackOf (r : Nat → Word) : Word × Nat := (r 2 - 17792#64, 17792)

/-- What the caller provides. A0 is the `ChainstateManager` at `c`, A1 the header `x`, A2 the
state and A3 the place for the entry or null. The parameters `P` of the network are at `a`,
and `genesis` is the hash of the first block. -/
structure Site (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (cell a c : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell m
  /-- The code and the texts. -/
  code : Code p m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (stackOf r)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 17792#64) 17792
  /-- The first argument. -/
  r10 : r 10 = c
  /-- The header. -/
  header : HeaderAt p (r 11) x m
  /-- The manager and the parameters. -/
  manager : ContextHeader.ManagerAt p c a P m
  /-- The hash of the first block is never written. -/
  first : Given p 1 (a, 32)
  /-- Its value. -/
  firstValue : Spells a genesis.bytes m
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 12) m
  /-- The state is not on the stack. -/
  stateGap : Apart (stackOf r) (r 12, 72)
  /-- The program may write the place for the entry. -/
  place : r 13 ≠ 0#64 → Owned p.readable p.writable 8 (r 13, 8) ∧ H.Owned m (r 13) 8 ∧
    Apart (stackOf r) (r 13, 8) ∧ Apart (r 12, 72) (r 13, 8)
  /-- The index. -/
  index : HeaderIndexAt p H c I m
  /-- The index is apart from the other places. -/
  indexGap : ∀ q ∈ I.parts c, Apart (stackOf r) q ∧ Apart (r 12, 72) q ∧
    (r 13 ≠ 0#64 → Apart (r 13, 8) q)
  /-- The index has the first block. -/
  known : I.Has genesis
  /-- There is room for one more header. -/
  more : I.nodes.length + 1 < 2 ^ 22
  /-- The allocator can grant the blocks. -/
  room : ∃ k, H.room m (k + acceptCost I)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
