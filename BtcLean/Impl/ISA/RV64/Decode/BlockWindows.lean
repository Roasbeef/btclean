import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Decode.CodeWindow

/-!
  # The parts of btcd's block reader

  Checked claims:

  * `blockOpen.loaded` and the other theorems of this kind: the parts are loaded if the
    function is.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 100000

/-- The entry and the small buffer. -/
code_window blockOpen := (BtcdDecodeRV64.image .blockDecode) 0 138

/-- The header. -/
code_window blockHeader := (BtcdDecodeRV64.image .blockDecode) 136 82

/-- The number of transactions. -/
code_window blockCount := (BtcdDecodeRV64.image .blockDecode) 218 34

/-- The error for too many transactions. -/
code_window blockErrorCount := (BtcdDecodeRV64.image .blockDecode) 252 190

/-- The comparison of the number with the size of the input. -/
code_window blockSize := (BtcdDecodeRV64.image .blockDecode) 442 20

/-- The script buffer and the array of transactions. -/
code_window blockArena := (BtcdDecodeRV64.image .blockDecode) 462 126

/-- The return after a number that is too large for the input. -/
code_window blockSizeEnd := (BtcdDecodeRV64.image .blockDecode) 588 32

/-- The return after a number that is not complete. -/
code_window blockCountEnd := (BtcdDecodeRV64.image .blockDecode) 620 32

/-- The return after a header that is not complete. -/
code_window blockHeaderEnd := (BtcdDecodeRV64.image .blockDecode) 652 32

/-- The next transaction. -/
code_window blockNext := (BtcdDecodeRV64.image .blockDecode) 684 60

/-- The transaction joins the block. -/
code_window blockAppend := (BtcdDecodeRV64.image .blockDecode) 744 126

/-- The return after an error of a transaction. -/
code_window blockTxEnd := (BtcdDecodeRV64.image .blockDecode) 870 48

/-- The return without an error. -/
code_window blockDone := (BtcdDecodeRV64.image .blockDecode) 918 48

end BtcLean.Impl.ISA.RV64.Decode
