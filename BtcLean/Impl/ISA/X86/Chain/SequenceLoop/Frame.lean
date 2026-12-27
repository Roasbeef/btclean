import BtcLean.Impl.ISA.BlockImages.CoreHeaderAMD64
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.X86.Chain.SequenceLoop.Ending

/-!
  # A round of `CalculateSequenceLocks` in Core on x86-64

  The function visits one input after the other.
-/

namespace BtcLean.Impl.ISA.X86.Chain.SequenceLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (HeightsAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame of a round. The registers belong to the input `i`, and the heights
from the index `j` have their first values. -/
structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory) (b v : Word)
    (hs : List Nat) (i j : Nat) (l : Int × Int) (u : Nat → Word) (heap : Memory) : Prop
    extends Ending p fs r m b hs.length l u heap where
  /-- The code of the block index. -/
  index : Linked p CoreHeaderAMD64.image heap
  /-- The index of the input. -/
  u3 : u 3 = BitVec.ofNat 64 i
  /-- The start of the inputs. -/
  u6 : u 6 = v
  /-- The end of the inputs. -/
  u8 : u 8 = v + BitVec.ofNat 64 (104 * hs.length)
  /-- The vector of heights. -/
  u14 : u 14 = r 2
  /-- One thirteenth. -/
  u15 : u 15 = 5675921253449092805#64
  /-- The transaction. -/
  tx : readLE heap (r 4 - 112#64) 8 = r 7
  /-- The block. -/
  block : readLE heap (r 4 - 88#64) 8 = r 1
  /-- The heights. -/
  heights : HeightsAt b hs j heap

end BtcLean.Impl.ISA.X86.Chain.SequenceLoop
