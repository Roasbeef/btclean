import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Decode.CodeWindow

/-!
  # The last parts of btcd's transaction reader

  Checked claims:

  * `txWitness.loaded` and the other theorems of this kind: the parts are loaded if the
    function is.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 100000

/-- The test of the flag behind the outputs. -/
code_window txWitness := (BtcdDecodeRV64.image .txDecode) 2202 40

/-- The lock time and the memory for all scripts. -/
code_window txLockTime := (BtcdDecodeRV64.image .txDecode) 2238 120

/-- The copy of one signature script. -/
code_window txCopyInput := (BtcdDecodeRV64.image .txDecode) 2350 178

/-- The copy of one witness item. -/
code_window txCopyItem := (BtcdDecodeRV64.image .txDecode) 2528 216

/-- The copy of one output script and the return. -/
code_window txCopyOutput := (BtcdDecodeRV64.image .txDecode) 2744 194

/-- The test whether there is a witness. -/
code_window txHasWitness := (BtcdDecodeRV64.image .txDecode) 3732 68

end BtcLean.Impl.ISA.RV64.Decode
