import BtcLean.Impl.ISA.RV64.SeparatorSite
import BtcLean.Impl.ISA.RV64.SeparatorCopy
import BtcLean.Impl.ISA.RV64.GoAppend
import BtcLean.Impl.ISA.Spend.ScriptSeparators

/-!
  # The runtime's knowledge at the entry of RV64 removeOpcodeRaw

  The runtime counts every byte that the call reads as in use. An allocation
  therefore leaves these bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- What the runtime knows about the caller's bytes at the entry. -/
structure Owned (H : GoHeap) (m : Memory) (c : Call) (size : Nat) : Prop where
  /-- The stack area is in use. -/
  area : Span (H.live m) (c.sp - 104) 329
  /-- The runtime's records lie outside the stack area. -/
  records : ∀ x, H.records x → c.Off x
  /-- An allocation leaves the routine's frame and the argument slots alone. -/
  frame : Span (H.Safe c.sp m) c.sp 225
  /-- It leaves the other inputs alone. -/
  reads : Reads (H.Safe c.sp m) c size
  /-- It leaves the code alone. -/
  code : ∀ t ∈ texts, Span (H.Safe c.sp m) t.1 t.2.size
  /-- There is room for a buffer as large as the script. -/
  room : H.charge size ≤ H.room m

end BtcLean.Impl.ISA.RV64.Separators
