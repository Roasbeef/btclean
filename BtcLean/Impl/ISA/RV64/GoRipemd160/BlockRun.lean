import BtcLean.Impl.ISA.RV64.GoRipemd160.BlockCode
import BtcLean.Impl.ISA.RV64.Reflect.Generate
import BtcLean.Impl.ISA.Reflect.Five
import BtcLean.Impl.ISA.Reflect.Named
import BtcLean.Impl.ISA.Reflect.Ripemd160

/-!
  # A checked run of btcd's RIPEMD-160 block function on RV64

  The function has one loop over the blocks. The rounds of each block are
  loops with a counter, so the kernel follows them. They read the order of the
  words and the rotations from four tables. The run ends after the function
  stores the new chaining words.
-/

namespace BtcLean.Impl.ISA.RV64.GoRipemd160

open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The address of the first of the four tables. -/
def tablesBase : Nat := 0xa1aa80

/-- The entries of the four tables in the order of their addresses. -/
def tableEntries : List Nat :=
  BtcLean.Ripemd160.leftOrder.toList ++ BtcLean.Ripemd160.leftShift.toList.map UInt32.toNat ++
    BtcLean.Ripemd160.rightOrder.toList ++ BtcLean.Ripemd160.rightShift.toList.map UInt32.toNat

/-- The memory of one pass: the words of the block, the chaining words and the tables. -/
def blockShapes : List Shape :=
  [⟨1, 8, 64, 8, false⟩, ⟨2, 0, 20, 8, true⟩, ⟨0, tablesBase, 2560, 8, false⟩]

/-- The registers before the rounds of a block. The chaining words have the names 1 to 5. -/
def loopRegs : List Value := (List.range 32).map fun i => match i with
  | 0 => .addr 0 0
  | 2 => .addr 1 0
  | 5 => .addr 1 8
  | 6 => .addr 6 0
  | 7 | 8 | 9 => .word .loose (.name (i - 6))
  | 10 => .addr 2 0
  | 11 => .addr 3 0
  | 12 => .addr 4 0
  | 13 => .addr 7 0
  | 14 => .word .loose (.name 4)
  | 15 => .word .loose (.name 5)
  | 18 => .addr 0 16
  | 27 => .addr 5 0
  | _ => .top

/-- The state before the rounds of a block. Names 6 to 21 are the words of the block. -/
def loopStart : Snapshot where
  pc := 0x2b3e7c
  regs := loopRegs
  cells := [pairs .name 6 8, five .name 1, tableEntries.map fun k => .whole (.addr 0 k)]

/-- The chaining words. -/
def stateWords : List Expr := names 1 5

/-- The words of the block. -/
def blockWords : List Expr := names 6 16

/-- The rounds of one block. -/
def blockPhases : List Phase := [
  .run `last 5700,
  .also `news (Ripemd160.compressRun · stateWords blockWords)]

reflect_wide blockCode blockShapes 22 loopStart blockPhases

end BtcLean.Impl.ISA.RV64.GoRipemd160
