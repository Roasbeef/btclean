import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.Reflect.Sha256
import BtcLean.Impl.ISA.X86.GoBlock.Pass
import BtcLean.Impl.ISA.X86.GoSha256.BlockCode

/-!
  # A checked run of btcd's SHA-256 block function on x86-64

  The run has the 64 rounds of one block. It ends in front of the sums with the
  old chaining words.
-/

namespace BtcLean.Impl.ISA.X86.GoSha256

open BtcLean.Impl.ISA.X86.GoBlock
open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The address of the round constants. -/
def constantsBase : Nat := 0xf7eee0

/-- The registers of the chaining words. -/
def wordRegs : List Nat := [2, 6, 8, 9, 10, 11, 12, 13]

/-- The table of the round constants. -/
def tables : List Shape := [⟨0, constantsBase, 256, 1, false⟩]

/-- The round constants. -/
def rows : List (List Cell) :=
  [pairs (fun i => .const BtcLean.Sha256.roundConstants[i]!.toNat) 0 32]

/-- The memory of one pass. -/
def blockShapes : List Shape := passShapes 0x150 tables

/-- The state before the rounds of a block. -/
def loopStart : Snapshot := passStart 0x90f2ab 0x150 wordRegs rows

/-- The rounds of one block. -/
def blockStages : List (Stage Snapshot) := [
  .run `last 5122,
  .also `news (Sha256.compressRun · (names 1 8) (names 9 16))]

reflect_amd64 blockCode blockShapes 25 loopStart blockStages

/-- The recorded words are the result of the compression function. -/
theorem news_eq : Sha256.compressRun setting.table (names 1 8) (names 9 16) = .ok news :=
  eq_of_gives (by decide +kernel)

/-- The rounds with the comparisons of the recorded state. -/
noncomputable def run : PassRun where
  code := blockCode
  table := setting.table
  entry := 0x90f2ab
  frame := 0x150
  words := wordRegs
  olds := [.reg 15, .slot 0x124, .slot 0x120, .slot 0x11c, .slot 0x118, .slot 0x114, .slot 0x110,
    .slot 0x10c]
  tables := tables
  rows := rows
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

end BtcLean.Impl.ISA.X86.GoSha256
