import BtcLean.Impl.ISA.RV64.Decode.ReadTxIn
import BtcLean.Impl.ISA.RV64.Decode.ReadTxOut

/-!
  # What the readers of btcd need

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word)
open Go

/-- What the readers of btcd need. -/
structure ReaderLibrary (G : Program) (S : Given) (pool : Nat → Word) : Prop where
  /-- The runtime of Go. -/
  rt : Runtime G
  /-- The library for error messages. -/
  msg : MessageLibrary G
  /-- Other library functions. -/
  lib : DecodeLibrary G
  /-- The global variables. -/
  gl : ReadGlobals G S
  /-- The constants. -/
  tables : DecodeTables G S
  /-- The names of the script fields. -/
  names : FieldNames G S
  /-- The pools of chunks. -/
  pools : ScriptPools G pool
  /-- The addresses of these pools. -/
  pg : PoolGlobals G S pool

end BtcLean.Impl.ISA.RV64.Decode
