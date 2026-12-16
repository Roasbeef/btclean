import BtcLean.Impl.ISA.RV64.Window
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # RV64 boundaries for both tokenizers and their callers

  Checked claims:
  * All four symbols decode up to their exact ends, including the error paths.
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

/-- The 548-byte Core GetScriptOp contains 185 instructions, 96 compressed. -/
theorem getOp_decode_counts : decodeCounts coreRV64GetOp 0 274 = some (185, 96) := by
  rw [← countSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

/-- The 226-byte Core GetSigOpCount contains 86 instructions, 59 compressed. -/
theorem sigOps_decode_counts : decodeCounts coreRV64SigOps 0 113 = some (86, 59) := by
  rw [← countSuffix_eq (by decide) _ _ (by decide)]
  decide +kernel

-- The linked SUBW and the MULW control differ only in the high function field.
-- The reserved neighbor and the incomplete instruction still fail to decode.
example : decodeAt #[0x3b, 0x87, 0xf5, 0x02] 0 = some (.mulw 14 11 15, 4) ∧
    decodeAt coreRV64GetOp 62 = some (.subw 14 11 15, 4) ∧
    decodeAt #[0x3b, 0x87, 0xf5, 0x04] 0 = none ∧
    decodeAt (coreRV64GetOp.extract 0 65) 62 = none := by decide +kernel

end BtcLean.Impl.ISA.RV64
