import BtcLean.Impl.ISA.RV64.Window
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # RV64 boundaries for the fork tokenizer and OP_SUCCESS scanner

  Checked claims:
  * Both symbols decode up to their exact ends, including the error paths.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 16384

/-- The 168-byte scanner contains 52 instructions, including 20 compressed ones. -/
theorem scan_decode_counts : decodeCounts btcdRV64Scan 0 84 = some (52, 20) := by
  rw [← countSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

/-- The 1174-byte tokenizer contains 336 instructions, including 85 compressed ones. -/
theorem next_decode_counts : decodeCounts btcdRV64Next 0 587 = some (336, 85) := by
  rw [← countSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

end BtcLean.Impl.ISA.RV64
