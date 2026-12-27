import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointAt
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolAt
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.Setting

/-!
# The conditions of a new node of a coin cache on x86-64

`_M_allocate_node` gets the allocator of the table, which holds the address of the pool, and a
pointer to the address of an outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (OutPointAt PoolAt poolParts)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The function is at its entry with the pool at `P` and the outpoint `o` at `a`. -/
structure NodeSite (p : Permissions) (lib : Library) (H : Heap (UserData p)) (P a : Word)
    (o : OutPoint) (cells free : List (Word × Nat)) (rest : Word × Nat)
    (links chunks : List (Word × Nat)) (fs : Word) (r : Nat → Word) (m : Memory) : Prop where
  /-- The code and the libraries. -/
  setting : CoinSetting p lib H fs m
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  stackTaken : H.Owned m (r 4 - 4152#64) 4160
  /-- The allocator of the table. -/
  owner : Shown (reads p) 8 (r 7, 8)
  /-- It is in use. -/
  ownerTaken : H.Owned m (r 7) 8
  /-- It holds the address of the pool. -/
  pool : readLE m (r 7) 8 = P
  /-- The pointer to the address of the outpoint. -/
  arg : Shown (reads p) 8 (r 6, 8)
  /-- It is in use. -/
  argTaken : H.Owned m (r 6) 8
  /-- It leads to the outpoint. -/
  key : readLE m (r 6) 8 = a
  /-- The outpoint. -/
  point : OutPointAt (user p) a o m
  /-- The program never writes it, or it is in use. -/
  pointStill : Fixed (writes p) (a, 36) ∨ H.Owned m a 36
  /-- The pool. -/
  pooled : PoolAt (user p) H P cells free rest links chunks m
  /-- The pool is not on the stack. -/
  stackOff : ∀ f ∈ poolParts P links chunks, Apart (r 4 - 4152#64, 4160) f
  /-- The arguments are not in the pool. -/
  argOff : ∀ f ∈ poolParts P links chunks, Apart (r 6, 8) f
  /-- Neither is the outpoint. -/
  pointOff : ∀ f ∈ poolParts P links chunks, Apart (a, 36) f
  /-- The allocator is not on the stack of the function. -/
  zero : Apart (r 4 - 4152#64, 4160) (r 7, 8)
  /-- Neither is the argument. -/
  one : Apart (r 4 - 4152#64, 4160) (r 6, 8)
  /-- Neither is the outpoint. -/
  two : Apart (r 4 - 4152#64, 4160) (a, 36)
  /-- There is room for a chunk and for a node of the list. -/
  room : ∃ k, H.room m (k + 6)

end BtcLean.Impl.ISA.X86.Chain
