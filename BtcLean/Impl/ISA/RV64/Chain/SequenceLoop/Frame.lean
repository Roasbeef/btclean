import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.RV64.Chain.SequenceLoop.Ending

/-!
  # The frame of a round in `CalculateSequenceLocks` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.SequenceLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame of a round. The registers belong to the input `i`, and the heights
from the index `j` have their first values. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (m : Memory)
    (b v : Word) (hs : List Nat) (i j : Nat) (l : Int × Int) (u : Nat → Word) (heap : Memory) :
    Prop extends Ending p lib cell r m b hs.length l u heap where
  /-- The code of the block index. -/
  index : Linked p CoreHeaderRV64.image heap
  /-- The block. -/
  u8 : u 8 = r 13
  /-- The start of the inputs. -/
  u10 : u 10 = v
  /-- The end of the inputs. -/
  u16 : u 16 = v + BitVec.ofNat 64 (104 * hs.length)
  /-- The bit that selects a lock by time. -/
  u19 : u 19 = 4194304#64
  /-- The mask of the value. -/
  u21 : u 21 = 65535#64
  /-- The index of the input. -/
  u22 : u 22 = BitVec.ofNat 64 i
  /-- The transaction. -/
  u23 : u 23 = r 10
  /-- The offset of the input. -/
  u24 : u 24 = BitVec.ofNat 64 (104 * i)
  /-- The vector of heights. -/
  u25 : u 25 = r 12
  /-- One thirteenth. -/
  u26 : u 26 = 5675921253449092805#64
  /-- The mask of the shifted value. -/
  mask : readLE heap (r 2 - 208#64) 8 = 33553920#64
  /-- The heights. -/
  heights : HeightsAt b hs j heap

end BtcLean.Impl.ISA.RV64.Chain.SequenceLoop
