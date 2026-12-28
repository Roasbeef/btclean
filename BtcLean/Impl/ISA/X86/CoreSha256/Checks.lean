import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.X86.CoreSha256.Transform
import BtcLean.Impl.ISA.X86.Reflect.Branch
import BtcLean.Impl.ISA.X86.Reflect.Renew
import BtcLean.Impl.ISA.X86.Reflect.Return

/-!
  # Comparisons between the recorded states of the SHA-256 block function

  The kernel computes each comparison.

  Checked claims:

  * the state after one block is the state at the head of the loop for the next
    block
  * the chaining words after one block are the result of the compression
    function in `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect

/-- The table has the mask for all lanes. -/
theorem table_ready : setting.table.Ready := by
  change setting.table.mask = lanes capacity
  decide +kernel

/-- The recorded words are the result of the compression function. -/
theorem news_eq : Sha256.compressRun setting.table stateWords blockWords = .ok news :=
  eq_of_gives (by decide +kernel)

/-- The names of the start are free. -/
theorem table_opens : setting.table.opens 24 = true := by decide +kernel

/-- The function computes eight new words. -/
theorem news_length : news.length = 8 := by decide +kernel

/-- The first iteration starts at the head of the loop. -/
theorem head_loop : head.fits loop = true := by decide +kernel

/-- The state after one block is the state at the head for the next block. -/
theorem last_loop :
    setting.renews [0, 0, 0, 0, 64, 0xffffffffffffffff] news 3 last loop = true := by
  decide +kernel

/-- After the last block, the function continues with its last part. -/
theorem last_leave : setting.renews [] news 3 last leave = true := by decide +kernel

/-- The branch after a block keeps the registers and the memory. -/
theorem last_same {pc : Nat} : last.fitsData { last with pc := pc, flags := .none } = true := by
  change last.fitsData last = true
  decide +kernel

/-- The number of blocks at the entry. -/
theorem entry_count : (entry.reg 2).fits (.whole (.addr 5 0)) = true := by decide +kernel

/-- The number of remaining blocks after a block, less two. -/
theorem last_count : (last.reg 0).fits (.whole (.addr 5 0xfffffffffffffffe)) = true := by
  decide +kernel

/-- The head of the loop has the words of the next block. -/
theorem loop_block : Cells.fitsRow (pairs .reversed 9 8) (nth [] 3 loop.cells) = true := by
  decide +kernel

/-- The last part of the function does not use the message. -/
theorem leave_block : Cells.fitsRow [] (nth [] 3 leave.cells) = true := by decide +kernel

/-- The chaining words at the return. -/
theorem done_state : Cells.fitsRow (nth [] 2 done.cells) (pairs .name 1 4) = true := by
  decide +kernel

/-- The stack pointer at the return. -/
theorem done_top : (done.reg 4).fits (.whole (.addr 2 200)) = true := by decide +kernel

/-- The registers at the return. -/
theorem done_regs : done.keeps Wide.saved = true := by decide +kernel

/-- The test at the entry reads the number of blocks. -/
theorem fetch_test : fetch setting.code entry.pc = some (.test 64 (.reg 2) (.reg 2), 3) := by
  decide +kernel

/-- The branch at the entry. -/
theorem fetch_skip : fetch setting.code (entry.pc + 3) = some (.jcc 4 0x2982, 6) := by
  decide +kernel

/-- The comparison after a block tests the number of the remaining blocks. -/
theorem fetch_compare : fetch setting.code last.pc =
    some (.alu .cmp 64 (.reg 0) (.imm 0xffffffffffffffff), 4) := by decide +kernel

/-- The branch after a block. -/
theorem fetch_again : fetch setting.code (last.pc + 4) =
    some (.jcc 5 0xffffffffffffd6ba, 6) := by decide +kernel

/-- The last instruction returns. -/
theorem fetch_return : fetch setting.code done.pc = some (.ret, 1) := by decide +kernel

/-- The branches continue at the start of the recorded states. -/
theorem targets : entry.pc + 3 + 6 = first.pc ∧ last.pc + 4 + 6 = leave.pc ∧
    branchTarget (last.pc + 4 + 6) 0xffffffffffffd6ba true = loop.pc ∧
    last.pc < 0x845200 ∧ entry.pc < 0x845200 := by decide +kernel

/-- The branch at the entry keeps the registers and the memory. -/
theorem entry_first : entry.fitsData first = true ∧ Marks.fits .none first.flags = true := by
  decide +kernel

end BtcLean.Impl.ISA.X86.CoreSha256
