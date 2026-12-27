import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Decode.CodeWindow

/-!
  # The first parts of btcd's transaction reader

  Checked claims:

  * `txOpen.loaded` and the other theorems of this kind: the parts are loaded if the
    function is.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 100000

/-- The entry and the reset of the script buffer. -/
code_window txOpen := (BtcdDecodeRV64.image .txDecode) 0 164

/-- The version and the first count. -/
code_window txVersion := (BtcdDecodeRV64.image .txDecode) 162 160

/-- The error for a wrong flag. -/
code_window txErrorFlag := (BtcdDecodeRV64.image .txDecode) 322 142

/-- The second count. -/
code_window txSecondCount := (BtcdDecodeRV64.image .txDecode) 464 80

/-- The errors of the first reads. -/
code_window txShort := (BtcdDecodeRV64.image .txDecode) 936 24

end BtcLean.Impl.ISA.RV64.Decode
