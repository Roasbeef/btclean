import BtcLean.Impl.ISA.X86.CacheInsertSwap

/-!
  # The current entry of an insertion in registers on x86-64

  The insertion keeps the current entry in the frame and in four registers.
-/

namespace BtcLean.Impl.ISA.X86.CacheInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open Core (CacheImports CacheTable)

/-- The registers have the current entry. -/
structure Copied (sp : Word) (t : State) : Prop where
  /-- The first word of the entry. -/
  first : t.regs 16 = readLE t.mem (sp + 32#64) 8
  /-- The second word. -/
  second : t.regs 17 = readLE t.mem (sp + 40#64) 8
  /-- The third word. -/
  third : t.regs 7 = readLE t.mem (sp + 48#64) 8
  /-- The fourth word. -/
  fourth : t.regs 15 = readLE t.mem (sp + 56#64) 8

end BtcLean.Impl.ISA.X86.CacheInsert
