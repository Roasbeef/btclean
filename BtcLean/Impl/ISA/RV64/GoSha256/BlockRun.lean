import BtcLean.Impl.ISA.RV64.GoSha256.BlockCode
import BtcLean.Impl.ISA.RV64.Reflect.Generate
import BtcLean.Impl.ISA.Reflect.Named
import BtcLean.Impl.ISA.Reflect.Sha256

/-!
  # A checked run of btcd's SHA-256 block function on RV64

  The function has one loop. Each pass compresses one block. It keeps the
  last 16 words of the message schedule in its frame and reads the round
  constants from memory.
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The address of the round constants. -/
def constantsBase : Nat := 0xa44ea0

/-- The memory of one pass: the words of the schedule, the chaining words, the block and the
round constants. -/
def blockShapes : List Shape := [
  ⟨1, 8, 64, 8, true⟩, ⟨2, 0, 32, 8, true⟩, ⟨3, 0, 64, 1, false⟩, ⟨0, constantsBase, 256, 8, false⟩]

/-- The function calls no library function to reverse bytes. -/
def noReverse : Nat := 1

/-- The registers at the head of the loop. The working variables have the names 1 to 8. -/
def loopRegs : List Value := (List.range 32).map fun i =>
  if 10 ≤ i ∧ i < 18 then .word .loose (.name (i - 9)) else match i with
    | 0 => .addr 0 0
    | 2 => .addr 1 0
    | 18 => .addr 0 constantsBase
    | 19 => .addr 1 8
    | 20 => .addr 2 0
    | 27 => .addr 5 0
    | 28 => .addr 4 0
    | 29 => .addr 3 0
    | _ => .top

/-- The state at the head of the loop. Names 9 to 24 are the words of the block. -/
def loopStart : Snapshot where
  pc := 0x3f3486
  regs := loopRegs
  cells := [List.replicate 8 (.whole .top), pairs .name 1 4, pairs .reversed 9 8,
    pairs (fun i => .const BtcLean.Sha256.roundConstants[i]!.toNat) 0 32]

/-- The chaining words. -/
def stateWords : List Expr := names 1 8

/-- The words of the block. -/
def blockWords : List Expr := names 9 16

/-- One pass through the loop. -/
def blockPhases : List Phase := [
  .run `last 3817,
  .also `news (Sha256.compressRun · stateWords blockWords)]

reflect_run blockCode blockShapes noReverse 25 loopStart blockPhases

end BtcLean.Impl.ISA.RV64.GoSha256
