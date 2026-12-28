import BtcLean.Impl.ISA.RV64.GoSha1.BlockCode
import BtcLean.Impl.ISA.RV64.Reflect.Generate
import BtcLean.Impl.ISA.Reflect.Named
import BtcLean.Impl.ISA.Reflect.Sha1

/-!
  # A checked run of btcd's SHA-1 block function on RV64

  The function has one loop over the blocks. The rounds of each block are
  loops with a counter, so the kernel follows them. The run ends before the
  function adds the old chaining words.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha1

open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The memory of one pass: the words of the schedule and the block. -/
def blockShapes : List Shape := [⟨1, 8, 64, 8, true⟩, ⟨3, 0, 64, 1, false⟩]

/-- The registers before the rounds of a block. The chaining words have the names 1 to 5. -/
def loopRegs : List Value := (List.range 32).map fun i => match i with
  | 0 => .addr 0 0
  | 2 => .addr 1 0
  | 5 => .addr 1 8
  | 6 | 7 | 8 | 9 => .word .loose (.name (i - 5))
  | 10 => .addr 2 0
  | 11 => .addr 3 0
  | 12 => .addr 4 0
  | 13 => .addr 6 0
  | 14 => .word .loose (.name 5)
  | 27 => .addr 5 0
  | _ => .top

/-- The state before the rounds of a block. Names 6 to 21 are the words of the block. -/
def loopStart : Snapshot where
  pc := 0x14d058
  regs := loopRegs
  cells := [List.replicate 8 (.whole .top), pairs .reversed 6 8]

/-- The chaining words. -/
def stateWords : List Expr := names 1 5

/-- The words of the block. -/
def blockWords : List Expr := names 6 16

/-- The rounds of one block. -/
def blockPhases : List Phase := [
  .run `last 3945,
  .also `ends (Sha1.roundsRun · stateWords blockWords)]

reflect_wide blockCode blockShapes 22 loopStart blockPhases

end BtcLean.Impl.ISA.RV64.GoSha1
