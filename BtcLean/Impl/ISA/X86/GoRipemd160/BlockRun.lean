import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.Reflect.Ripemd160
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockShape
import BtcLean.Impl.ISA.X86.Reflect.Command

/-!
  # A checked run of btcd's RIPEMD-160 block function on x86-64

  The run has the 160 rounds of one block. It ends after the function stores
  the new chaining words.
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The chaining words. -/
def stateWords : List Expr := names 1 5

/-- The words of the block. -/
def blockWords : List Expr := names 6 16

/-- The rounds of one block. -/
def blockStages : List (Stage Snapshot) := [
  .run `last 4654,
  .also `news (Ripemd160.compressRun · stateWords blockWords)]

reflect_amd64 blockCode blockShapes 22 blockStart blockStages

/-- The recorded words are the result of the compression function. -/
theorem news_eq : Ripemd160.compressRun setting.table stateWords blockWords = .ok news :=
  eq_of_gives (by decide +kernel)

/-- The registers that have their old values after the rounds. -/
def keptRegs : List Nat := [0, 1, 2, 3, 4, 5, 7, 14, 46, 47, 48]

/-- The table has the mask for all lanes. -/
theorem table_ready : setting.table.Ready := by
  change setting.table.mask = lanes capacity
  decide +kernel

/-- The names of the start are free. -/
theorem table_opens : setting.table.opens 21 = true := by decide +kernel

/-- The run ends after the stores. -/
theorem last_pc : last.pc = 0x774bd9 := by decide +kernel

/-- The pointers and counters are the old ones. -/
theorem last_kept : (keptRegs.all fun j => (last.reg j).fits (startReg j)) = true := by
  decide +kernel

/-- The new chaining words are stored. -/
theorem last_state : Cells.fitsRow (nth [] 4 last.cells)
    (five (fun i => nth (.const 0) i news) 0) = true := by decide +kernel

end BtcLean.Impl.ISA.X86.GoRipemd160
