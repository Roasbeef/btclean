import BtcLean.Impl.ISA.RV64.CoreShortHash.BlockShape
import BtcLean.Impl.ISA.RV64.Reflect.Stretch

/-!
  # What the kernel checks about a block function

  A checked run has the recorded states of a block function and the comparisons
  between them. Everything else about the two block functions follows from
  these facts.
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Reflect

/-- The fixed data of the run of a block function. -/
def blockSetting (table : Table) (code : CodeNumeral) (frame : Nat) : Setting :=
  ⟨table, blockShapes frame, code, reverseEntry⟩

/-- A checked run of the block function of a hash. -/
structure BlockRun (h : ShortHash) where
  /-- The linked code. The function starts with the first instruction. -/
  code : CodeNumeral
  /-- The size of the stack frame. -/
  frame : Nat
  /-- The named words. -/
  table : Table
  /-- The state at the check of the stack guard. -/
  body : Snapshot
  /-- The state at the start of the epilogue. -/
  restore : Snapshot
  /-- The state at the return. -/
  restored : Snapshot
  /-- The new chaining words. -/
  news : List Expr
  /-- The frame consists of double words, and it is small. -/
  frameSize : frame % 8 = 0 ∧ frame ≤ 640
  /-- The mask of the table covers all lanes. -/
  ready : table.Ready
  /-- The names of the start are free. -/
  opens : table.opens 21 = true
  /-- The checked stretch from the entry. -/
  first : (blockSetting table code frame).Leads (blockStart h code.base frame) body
  /-- The checked epilogue. -/
  second : (blockSetting table code frame).Leads restore restored
  /-- The new words are the result of the compression function. -/
  compressed : compressRun h table stateWords blockWords = .ok news
  /-- The stack guard has not changed. -/
  guard : (body.reg 15).fits (.addr 0 0) = true
  /-- The instruction that tests this. -/
  test : ∃ d w, code.fetch body.pc = some (.bne 15 0 d, w)
  /-- The epilogue starts after this instruction. -/
  next : (blockSetting table code frame).target body.pc false = restore.pc
  /-- The test keeps the registers and the memory. -/
  same : body.fitsData restore = true
  /-- The instructions at the end of both stretches have even addresses. -/
  even : body.pc % 2 = 0 ∧ restored.pc % 2 = 0
  /-- The last instruction returns. -/
  back : ∃ w, code.fetch restored.pc = some (.jalr 0 1 0, w)
  /-- The return address is the one of the caller. -/
  link : restored.reg 1 = .addr 101 0
  /-- The registers of the caller. -/
  regs : ((restored.reg 2).fits (.addr 1 frame) &&
    [1, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
      fun i => (restored.reg i).fits (.addr (100 + i) 0)) = true
  /-- The chaining words at the return. -/
  state : Cells.fitsRow (nth [] 1 restored.cells)
    (five (fun i => nth (.const 0) i news) 0) = true

end BtcLean.Impl.ISA.RV64.CoreShortHash
