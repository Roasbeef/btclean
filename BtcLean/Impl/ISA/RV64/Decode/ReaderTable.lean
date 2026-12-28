import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # The methods of a bytes.Buffer

  Checked claims: this module only has a definition.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The method table of `*bytes.Buffer` as an `io.Reader`. -/
abbrev bufferReaderTable : Word := 0x5e7a00#64

end BtcLean.Impl.ISA.RV64.Decode
