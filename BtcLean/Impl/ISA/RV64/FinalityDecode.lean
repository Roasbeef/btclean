import BtcLean.Impl.ISA.RV64.Fetch
import BtcLean.Impl.ISA.FinalityImages
import BtcLean.Impl.Btcd.RiscV.Image

/-!
  # RV64 finality image checks

  The linear scan checks the entire symbol, including padding and paths that a
  valid caller might never take. It makes no claim about control flow.

  Checked claims:
  * The release and fork have identical finality instructions at different addresses.
  * Both the fork and Core decode up to the exact end of their finality symbols.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV BtcLean.Impl.ISA.FinalityImages

/-- Count instructions and compressed instructions up to the exact end of the
symbol. Unsupported bytes, partial instructions and exhausted fuel give no result. -/
def decodeCounts (code : Array (BitVec 8)) (off : Nat) : Nat → Option (Nat × Nat)
  | 0 => if off = code.size then some (0, 0) else none
  | k + 1 => do
    if off = code.size then return (0, 0)
    let (_, width) ← decodeAt code off
    let (total, compressed) ← decodeCounts code (off + width) k
    return (total + 1, compressed + if width = 2 then 1 else 0)

/-- The fork links the unchanged release finality code at a different address. -/
theorem same_finality_bytes : btcdRV64 = image ∧ btcdRV64Entry ≠ entry := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The 162-byte btcd symbol decodes as 50 instructions, 19 compressed. -/
theorem btcd_decode_counts : decodeCounts btcdRV64 0 81 = some (50, 19) := by
  decide +kernel

set_option maxRecDepth 4096 in
/-- The 114-byte Core symbol decodes as 41 instructions, 25 compressed. -/
theorem core_decode_counts : decodeCounts coreRV64 0 57 = some (41, 25) := by
  decide +kernel

end BtcLean.Impl.ISA.RV64
