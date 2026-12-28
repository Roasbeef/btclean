import BtcLean.Impl.ISA.X86.BtcdDecode.ReadTxIn
import BtcLean.Impl.ISA.X86.BtcdDecode.ReadTxOut

/-!
  # What the readers of btcd need on x86-64

  Checked claims: this module only has definitions.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.X86.Go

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

end BtcLean.Impl.ISA.X86.BtcdDecode
