import BtcLean.Impl.ISA.X86.ProgramEntry
import BtcLean.Impl.ISA.X86.ScriptHashResult
import BtcLean.Impl.ISA.X86.WitnessProgramExit

/-!
  # The record `ProgramKind`

  The registers after the size test. R13 has the status pointer and R14 the
  witness items.

  Checked claims: none. The module only states the type for `WitnessProgramStart`.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open BtcLean.Impl.ISA.X86.ScriptHash (spendValue spendStatus)
open BtcLean.Script (SpendError)
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The registers after the size test. R13 has the status pointer and R14
the witness items. -/
structure ProgramKind (C : ProgramCall) (src : Word) (n : Nat) (v : State) : Prop where
  /-- The size of all headers. -/
  bytes : v.regs 0 = word (24 * n)
  /-- The status pointer, still in its argument register. -/
  arg : v.regs 9 = C.err
  /-- The number of items. -/
  count : v.regs 12 = word n
  /-- The status pointer. -/
  status : v.regs 13 = C.err
  /-- The items. -/
  items : v.regs 14 = src
  /-- XMM0 is clear. -/
  low : v.regs 16 = 0
  /-- So is its upper half. -/
  high : v.regs 17 = 0

end BtcLean.Impl.ISA.X86.Witness
