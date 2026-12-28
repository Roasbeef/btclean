import BtcLean.Impl.Btcd.RiscV.Instruction

/-!
  # Method tables of btcd's x86-64 decoders

  The decoders hand interface values to their callees. These are the addresses
  of the method tables in such values.

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word)

/-- The method table of `*bytes.Buffer` as an `io.Reader`. -/
abbrev bufferReaderTable : Word := 0xafc9a0#64

/-- The method table of an error that has only a text. -/
abbrev errorStringTable : Word := 0xafc4a0#64

/-- The method table of an error about a message. -/
abbrev messageErrorTable : Word := 0xafd680#64

end BtcLean.Impl.ISA.X86.BtcdDecode
