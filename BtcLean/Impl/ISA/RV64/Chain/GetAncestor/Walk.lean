import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex

/-!
  # The frame of `GetAncestor` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.GetAncestor

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame during the walk. -/
structure Walk (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (h : Nat) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreHeaderRV64.image heap
  /-- The entry and the branch below it. -/
  chain : BranchAt p (e :: rest) heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 32#64
  /-- The address of the guard. -/
  u6 : u 6 = cell
  /-- The wanted height. -/
  u11 : u 11 = BitVec.ofNat 64 h
  /-- The entry. -/
  u16 : u 16 = e.1
  /-- The number one. -/
  u17 : u 17 = 1#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 24#64) 8 = readLE heap cell 8
  /-- The changed memory. -/
  changes : Changes [(r 2 - 32#64, 32)] m heap

end BtcLean.Impl.ISA.RV64.Chain.GetAncestor
