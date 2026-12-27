import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.Site
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.Code
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # A call of `AcceptBlockHeader` in Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (FreshState Given HeaderAt HeaderIndex HeaderIndexAt Spells)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.RV64.Chain.ContextHeader (ManagerAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The stack of the function and of the functions that it calls. -/
abbrev stackOf (r : Nat → Word) : Word × Nat := (r 4 - 17448#64, 17448)

/-- This stack and the return address. -/
abbrev wholeOf (r : Nat → Word) : Word × Nat := (r 4 - 17448#64, 17456)

/-- What the caller provides. RDI is the `ChainstateManager` at `c`, RSI the header `x`, RDX
the state and RCX the place for the entry or null. The parameters `P` of the network are at
`a`, and `genesis` is the hash of the first block. -/
structure Site (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P : HeaderChainParams)
    (genesis : Hash256) (I : HeaderIndex) (x : BlockHeader) (fs a c : Word) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code and the texts. -/
  code : Code p m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (stackOf r)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. The return address belongs to it. -/
  stackTaken : H.Owned m (r 4 - 17448#64) 17456
  /-- The first argument. -/
  r7 : r 7 = c
  /-- The header. -/
  header : HeaderAt (user p) (r 6) x m
  /-- The manager and the parameters. -/
  manager : ManagerAt (user p) c a P m
  /-- The hash of the first block is never written. -/
  first : Given (user p) 1 (a, 32)
  /-- Its value. -/
  firstValue : Spells a genesis.bytes m
  /-- The state has no verdict yet. -/
  state : FreshState (user p) H (r 2) m
  /-- The state is not on the stack. -/
  stateGap : Apart (wholeOf r) (r 2, 72)
  /-- The program may write the place for the entry. -/
  place : r 1 ≠ 0#64 → Owned (reads p) (writes p) 8 (r 1, 8) ∧ H.Owned m (r 1) 8 ∧
    Apart (wholeOf r) (r 1, 8) ∧ Apart (r 2, 72) (r 1, 8)
  /-- The index. -/
  index : HeaderIndexAt (user p) H c I m
  /-- The index is apart from the other places. -/
  indexGap : ∀ q ∈ I.parts c, Apart (wholeOf r) q ∧ Apart (r 2, 72) q ∧
    (r 1 ≠ 0#64 → Apart (r 1, 8) q)
  /-- The index has the first block. -/
  known : I.Has genesis
  /-- There is room for one more header. -/
  more : I.nodes.length + 1 < 2 ^ 22
  /-- The allocator can grant the blocks. -/
  room : ∃ k, H.room m (k + acceptCost I)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
