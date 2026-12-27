import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.Reflect.Sha1
import BtcLean.Impl.ISA.X86.GoBlock.Pass
import BtcLean.Impl.ISA.X86.GoSha1.BlockCode

/-!
  # A checked run of btcd's SHA-1 block function on x86-64

  The run has the 80 rounds of one block. It ends in front of the sums with the
  old chaining words.
-/

namespace BtcLean.Impl.ISA.X86.GoSha1

open BtcLean.Impl.ISA.X86.GoBlock
open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The registers of the chaining words. -/
def wordRegs : List Nat := [2, 6, 8, 9, 10]

/-- The memory of one pass. -/
def blockShapes : List Shape := passShapes 0x70 []

/-- The state before the rounds of a block. -/
def loopStart : Snapshot := passStart 0x5992ea 0x70 wordRegs []

/-- The rounds of one block. -/
def blockStages : List (Stage Snapshot) := [
  .run `last 2747,
  .also `news (Sha1.compressRun · (names 1 5) (names 6 16))]

reflect_amd64 blockCode blockShapes 22 loopStart blockStages

/-- The recorded words are the result of the compression function. -/
theorem news_eq : Sha1.compressRun setting.table (names 1 5) (names 6 16) = .ok news :=
  eq_of_gives (by decide +kernel)

/-- The rounds with the comparisons of the recorded state. -/
noncomputable def run : PassRun where
  code := blockCode
  table := setting.table
  entry := 0x5992ea
  frame := 0x70
  words := wordRegs
  olds := [.reg 13, .reg 15, .reg 12, .reg 11, .slot 0x40]
  tables := []
  rows := []
  last := last
  news := news
  ready := by
    change setting.table.mask = lanes capacity
    decide +kernel
  opens := by decide +kernel
  room := by decide
  whole := by decide
  leads := last.leads
  kept := by decide +kernel
  sums := by decide +kernel
  old := by decide +kernel

end BtcLean.Impl.ISA.X86.GoSha1
