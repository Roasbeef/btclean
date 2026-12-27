import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.Objects

/-!
  # What `CalculateSequenceLocks` in Core on RV64 reads
-/

namespace BtcLean.Impl.ISA.RV64.Chain.SequenceLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the function reads. -/
structure Setting (p : Permissions) (r : Nat → Word) (m : Memory) (b v : Word) (xs : List TxIn)
    (hs : List Nat) (e : Word × BlockHeader) (rest : Branch) : Prop where
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4480#64, 4480)
  /-- The header of the vector of inputs. -/
  header : Given p 8 (r 10, 24)
  /-- The start of the inputs. -/
  first : readLE m (r 10) 8 = v
  /-- The end of the inputs. -/
  last : readLE m (r 10 + 8#64) 8 = v + BitVec.ofNat 64 (104 * xs.length)
  /-- The inputs are in the lower half of the addresses. -/
  room : v.toNat + 104 * xs.length < 2 ^ 63
  /-- The inputs. -/
  rows : Rows p (InputAt p) 104 v xs m
  /-- The header of the vector of heights. -/
  table : Shown p.readable 8 (r 12, 16)
  /-- The start of the heights. -/
  start : readLE m (r 12) 8 = b
  /-- The function does not change this header. -/
  tableStack : Apart (r 2 - 4480#64, 4480) (r 12, 16)
  /-- The heights are elsewhere. -/
  tableHeights : Apart (b, 4 * hs.length) (r 12, 16)
  /-- The heights. -/
  heights : Owned p.readable p.writable 4 (b, 4 * hs.length)
  /-- The heights are not on the stack. -/
  heightsStack : Apart (r 2 - 4480#64, 4480) (b, 4 * hs.length)
  /-- There is one height for each input. -/
  same : hs.length = xs.length
  /-- The block and the branch below it. -/
  chain : BranchAt p (e :: rest) m
  /-- The block. -/
  tip : r 13 = e.1
  /-- The block is not the genesis block. -/
  some : rest ≠ []
  /-- No coin is above the block. -/
  low : ∀ h ∈ hs, h ≤ rest.length
  /-- The block is far below the largest number of 32 bits. -/
  small : rest.length + 2 ^ 16 ≤ 2 ^ 31

end BtcLean.Impl.ISA.RV64.Chain.SequenceLoop
