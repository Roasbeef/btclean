import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The arguments of `CalculateSequenceLocks` in Core on x86-64

  The transaction is at RDI, the vector of heights at RDX and the block at RCX.
-/

namespace BtcLean.Impl.ISA.X86.Chain.SequenceLoop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch BranchAt Given InputAt Rows)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the function reads. -/
structure Setting (p : Permissions) (r : Nat → Word) (m : Memory) (b v : Word) (xs : List TxIn)
    (hs : List Nat) (e : Word × BlockHeader) (rest : Branch) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The stack. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4392#64, 4392)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The header of the vector of inputs. -/
  header : Given (user p) 8 (r 7, 24)
  /-- The start of the inputs. -/
  first : readLE m (r 7) 8 = v
  /-- The end of the inputs. -/
  last : readLE m (r 7 + 8#64) 8 = v + BitVec.ofNat 64 (104 * xs.length)
  /-- The inputs are in the lower half of the addresses. -/
  room : v.toNat + 104 * xs.length < 2 ^ 63
  /-- The inputs. -/
  rows : Rows (user p) (InputAt (user p)) 104 v xs m
  /-- The header of the vector of heights. -/
  table : Shown (reads p) 8 (r 2, 16)
  /-- The start of the heights. -/
  start : readLE m (r 2) 8 = b
  /-- The function does not change this header. -/
  tableStack : Apart (r 4 - 4392#64, 4392) (r 2, 16)
  /-- The heights are elsewhere. -/
  tableHeights : Apart (b, 4 * hs.length) (r 2, 16)
  /-- The heights. -/
  heights : Owned (reads p) (writes p) 4 (b, 4 * hs.length)
  /-- The heights are not on the stack. -/
  heightsStack : Apart (r 4 - 4392#64, 4400) (b, 4 * hs.length)
  /-- There is one height for each input. -/
  same : hs.length = xs.length
  /-- The block and the branch below it. -/
  chain : BranchAt (user p) (e :: rest) m
  /-- The block. -/
  tip : r 1 = e.1
  /-- The block is not the genesis block. -/
  some : rest ≠ []
  /-- No coin is above the block. -/
  low : ∀ h ∈ hs, h ≤ rest.length
  /-- The block is far below the largest number of 32 bits. -/
  small : rest.length + 2 ^ 16 ≤ 2 ^ 31

end BtcLean.Impl.ISA.X86.Chain.SequenceLoop
