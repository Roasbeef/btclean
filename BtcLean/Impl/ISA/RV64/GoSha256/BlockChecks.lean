import BtcLean.Impl.ISA.RV64.GoSha256.BlockRun
import BtcLean.Impl.ISA.RV64.Reflect.Renew
import BtcLean.Impl.ISA.Reflect.Gives

/-!
  # Comparisons between the recorded states of btcd's SHA-256 block function

  The kernel computes each comparison.

  Checked claims:

  * the state after one block is the state at the head of the loop for the next
    block
  * the chaining words after one block are the result of the compression
    function in `BtcLean/Crypto`
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect

/-- The table has the mask for all lanes. -/
theorem table_ready : setting.table.Ready := by
  change setting.table.mask = lanes capacity
  decide +kernel

/-- The recorded words are the result of the compression function. -/
theorem news_eq : Reflect.Sha256.compressRun setting.table stateWords blockWords = .ok news :=
  Reflect.eq_of_gives (by decide +kernel)

/-- The state after one block is the state at the head for the next block. -/
theorem again_loop : setting.renews [0, 0, 0, 64] news 2 again loopStart = true := by
  decide +kernel

/-- The names of the start are free. -/
theorem table_opens : setting.table.opens 24 = true := by decide +kernel

/-- The function computes eight new words. -/
theorem news_length : news.length = 8 := by decide +kernel

/-- The addresses of the recorded states. -/
theorem state_pcs : last.pc = 0x3f6b3a ∧ again.pc = loopStart.pc := by decide +kernel

/-- The address of the next block. -/
theorem last_chunk : (last.reg 29).fits (.addr 3 64) = true := by decide +kernel

/-- The end of the message. -/
theorem last_end : (last.reg 28).fits (.addr 4 0) = true := by decide +kernel

/-- The stack pointer and the goroutine after a block. -/
theorem last_kept : ((last.reg 2).fits (.addr 1 0) && (last.reg 27).fits (.addr 5 0)) = true := by
  decide +kernel

/-- The chaining words after a block. -/
theorem last_state : Cells.fitsRow (nth [] 1 last.cells)
    (pairs (fun i => nth (.const 0) i news) 0 4) = true := by decide +kernel

/-- The branch after a block compares the addresses. -/
theorem fetch_loop : blockCode.fetch 0x3f6b3a = some (.beq 28 29 8, 4) := by rfl

/-- The branch continues with the jump back or with the return. -/
theorem targets : setting.target 0x3f6b3a true = 0x3f6b42 ∧
    setting.target 0x3f6b3a false = back.pc := by decide +kernel

/-- The jump back starts with the registers and the memory after the block. -/
theorem last_back : last.fitsData back = true := by decide +kernel

end BtcLean.Impl.ISA.RV64.GoSha256
