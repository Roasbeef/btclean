import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.HashCode
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The registers of the search in a bucket of the header table on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain (hashCode)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic

/-- The registers during the walk. The node `y` is the current one and the word at `l`
leads to it. The function looks for the block hash `k` in the bucket `i` of the table `h`.
It was entered with the registers `r`. -/
structure Probing (h l : Word) (i : Nat) (k : Hash256) (y : Word) (r u : Nat → Word) :
    Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 24#64
  /-- The node. -/
  u0 : u 0 = y
  /-- The word that leads to the node. -/
  u8 : u 8 = l
  /-- The table. -/
  u7 : u 7 = h
  /-- The bucket. -/
  u9 : u 9 = BitVec.ofNat 64 i
  /-- The hash code. -/
  u10 : u 10 = hashCode k
  /-- The block hash. -/
  u11 : u 11 = r 2
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 5, 12, 13, 14, 15, 48] u r

end BtcLean.Impl.ISA.X86.Chain
