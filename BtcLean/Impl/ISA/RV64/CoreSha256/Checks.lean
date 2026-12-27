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

end BtcLean.Impl.ISA.RV64.CoreSha256
