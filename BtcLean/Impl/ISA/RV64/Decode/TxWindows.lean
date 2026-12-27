import BtcLean.Impl.ISA.BlockImages.BtcdDecodeRV64
import BtcLean.Impl.ISA.RV64.Decode.CodeWindow

/-!
  # The parts of btcd's transaction reader

  Checked claims:

  * `txErrorInputs.loaded` and the other theorems of this kind: the parts are loaded if
    the function is.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.BlockImages
open Wide

set_option maxRecDepth 100000

/-- The error about too many inputs. -/
code_window txErrorInputs := (BtcdDecodeRV64.image .txDecode) 544 170

/-- The arrays for the inputs. -/
code_window txInputStart := (BtcdDecodeRV64.image .txDecode) 714 246

/-- One step of the loop over the inputs. -/
code_window txInputStep := (BtcdDecodeRV64.image .txDecode) 960 324

/-- The count of the outputs. -/
code_window txOutputCount := (BtcdDecodeRV64.image .txDecode) 1362 40

/-- The error about too many outputs. -/
code_window txErrorOutputs := (BtcdDecodeRV64.image .txDecode) 1402 168

/-- The arrays for the outputs. -/
code_window txOutputStart := (BtcdDecodeRV64.image .txDecode) 1570 232

/-- One step of the loop over the outputs. -/
code_window txOutputStep := (BtcdDecodeRV64.image .txDecode) 1802 254

/-- The step to the next witness. -/
code_window txStackNext := (BtcdDecodeRV64.image .txDecode) 2986 22

/-- The count of the items of a witness and their array. -/
code_window txStackStart := (BtcdDecodeRV64.image .txDecode) 3004 242

/-- One step of the loop over the items of a witness. -/
code_window txItemStep := (BtcdDecodeRV64.image .txDecode) 3246 136

/-- The return with an error about the size of a witness. -/
code_window txStackShort := (BtcdDecodeRV64.image .txDecode) 3540 12

/-- The error about too many witness items. -/
code_window txErrorItems := (BtcdDecodeRV64.image .txDecode) 3552 168

/-- The return with an error about the count of witness items. -/
code_window txStackReturn := (BtcdDecodeRV64.image .txDecode) 3720 12

/-- The return with an error about a witness item. -/
code_window txItemReturn := (BtcdDecodeRV64.image .txDecode) 3800 12

end BtcLean.Impl.ISA.RV64.Decode
