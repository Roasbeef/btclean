import BtcLean.Impl.ISA.X86.CoreShortHash.BlockShape
import BtcLean.Impl.ISA.X86.Reflect.Return

/-!
  # What the kernel checks about a block function

  A checked run has the recorded state in front of the return and the
  comparisons of that state. Everything else about the two block functions
  follows from these facts.
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The fixed data of the run of a block function. -/
def blockSetting (table : Table) (code : CodeNumeral) : Setting := ⟨table, blockShapes, code⟩

/-- A checked run of the block function of a hash. -/
structure BlockRun (h : ShortHash) where
  /-- The linked code. The function starts with the first instruction. -/
  code : CodeNumeral
  /-- The named words. -/
  table : Table
  /-- The state in front of the return. -/
  last : Snapshot
  /-- The new chaining words. -/
  news : List Expr
  /-- The mask of the table covers all lanes. -/
  ready : table.Ready
  /-- The names of the start are free. -/
  opens : table.opens 21 = true
  /-- The checked stretch from the entry. -/
  leads : (blockSetting table code).Leads (blockStart h code.base) last
  /-- The new words are the result of the compression function. -/
  compressed : compressRun h table stateWords blockWords = .ok news
  /-- The next instruction returns. -/
  back : fetch code last.pc = some (.ret, 1)
  /-- The stack pointer is the one of the caller. -/
  top : (last.reg 4).fits (.whole (.addr 2 152)) = true
  /-- The saved registers and the direction flag are the ones of the caller. -/
  regs : last.keeps Wide.saved = true
  /-- The chaining words at the return. -/
  state : Cells.fitsRow (nth [] 2 last.cells) (five (fun i => nth (.const 0) i news) 0) = true

end BtcLean.Impl.ISA.X86.CoreShortHash
