import BtcLean.Impl.ISA.Reflect.Gives
import BtcLean.Impl.ISA.RV64.CoreSha256.Transform
import BtcLean.Impl.ISA.RV64.Reflect.Renew

/-!
  # Comparisons between the recorded states of the SHA-256 block function

  The kernel computes each comparison.

  Checked claims:

  * the state after one block is the state at the head of the loop for the next
    block
  * the chaining words after one block are the result of the compression
    function in `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect

/-- The table has the mask for all lanes. -/
theorem table_ready : setting.table.Ready := by
  change setting.table.mask = lanes capacity
  decide +kernel

/-- The recorded words are the result of the compression function. -/
theorem news_eq : Reflect.Sha256.compressRun setting.table stateWords blockWords = .ok news :=
  Reflect.eq_of_gives (by decide +kernel)

/-- The first iteration starts at the head of the loop. -/
theorem head_loop : head.fits loop = true := by decide +kernel

/-- The state after one block is the state at the head for the next block. -/
theorem again_loop : setting.renews [0, 0, 0, 64, 0xffffffffffffffff] news 2 again loop = true := by
  decide +kernel

/-- After the last block, the function continues with its last part. -/
theorem last_leave : setting.renews [] news 2 last leave = true := by decide +kernel

/-- The names of the start are free. -/
theorem table_opens : setting.table.opens 24 = true := by decide +kernel

/-- The function computes eight new words. -/
theorem news_length : news.length = 8 := by decide +kernel

/-- The addresses of the recorded states. -/
theorem state_pcs : entry.pc = 0x661b7c ∧ last.pc = 0x6655d0 ∧ compared.pc = 0x6655ea ∧
    restored.pc = 0x665624 ∧ transformStart.pc = 0x661b2c := by decide +kernel

/-- The jump back ends at the head of the loop. -/
theorem again_pc : again.pc = loop.pc := by decide +kernel

/-- The number of blocks at the entry. -/
theorem entry_count : (entry.reg 12).fits (.addr 4 0) = true := by decide +kernel

/-- The number of remaining blocks after a block, less two. -/
theorem last_count : (last.reg 15).fits (.addr 4 0xfffffffffffffffe) = true := by decide +kernel

/-- The other operand of the branch after a block. -/
theorem last_ones : (last.reg 11).fits (.addr 0 0xffffffffffffffff) = true := by decide +kernel

/-- The stack guard has not changed. -/
theorem compared_guard : (compared.reg 15).fits (.addr 0 0) = true := by decide +kernel

/-- The head of the loop has the words of the next block. -/
theorem loop_block : Cells.fitsRow (pairs .reversed 9 8) (nth [] 2 loop.cells) = true := by
  decide +kernel

/-- The last part of the function does not use the message. -/
theorem leave_block : Cells.fitsRow [] (nth [] 2 leave.cells) = true := by decide +kernel

/-- The chaining words at the return. -/
theorem restored_state : Cells.fitsRow (nth [] 1 restored.cells) (pairs .name 1 4) = true := by
  decide +kernel

/-- The return address at the return. -/
theorem restored_link : restored.reg 1 = .addr 101 0 :=
  Value.eq_of_same (by decide +kernel)

/-- The registers at the return. -/
theorem restored_regs : ((restored.reg 2).fits (.addr 1 640) &&
    [1, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27].all
      fun i => (restored.reg i).fits (.addr (100 + i) 0)) = true := by decide +kernel

/-- The branch at the entry tests the number of blocks. -/
theorem fetch_enter : transformCode.fetch 0x661b7c = some (.bne 12 0 6, 2) := by rfl

/-- The branch after a block tests the number of the remaining blocks. -/
theorem fetch_loop : transformCode.fetch 0x6655d0 = some (.beq 15 11 8, 4) := by rfl

/-- The branch before the return compares the stack guard. -/
theorem fetch_guard : transformCode.fetch 0x6655ea = some (.bne 15 0 0x3c, 2) := by rfl

/-- The last instruction returns. -/
theorem fetch_return : transformCode.fetch 0x665624 = some (.jalr 0 1 0, 2) := by rfl

/-- The branches continue at the start of the recorded states. -/
theorem targets : setting.target 0x661b7c true = first.pc ∧
    setting.target 0x6655d0 true = leave.pc ∧ setting.target 0x6655d0 false = back.pc ∧
    setting.target 0x6655ea false = restore.pc := by decide +kernel

/-- The branch at the entry keeps the registers and the memory. -/
theorem entry_first : entry.fitsData first = true := by decide +kernel

/-- The jump back starts with the registers and the memory after the block. -/
theorem last_back : last.fitsData back = true := by decide +kernel

/-- The comparison of the stack guard keeps the registers and the memory. -/
theorem compared_restore : compared.fitsData restore = true := by decide +kernel

end BtcLean.Impl.ISA.RV64.CoreSha256
