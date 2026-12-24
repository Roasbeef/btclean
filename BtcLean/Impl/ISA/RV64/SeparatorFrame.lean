import BtcLean.Impl.ISA.RV64.SeparatorReads

/-!
  # The permissions of one RV64 removeOpcodeRaw call

  The caller provides these permissions and distances for a script of the
  given length.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (codeApart)

set_option maxRecDepth 32768

/-- The permissions and distances that the caller provides for a script of the
given length. -/
structure Frame (p : Permissions) (c : Call) (size : Nat) : Prop where
  /-- The frame is eight-byte aligned. -/
  aligned : c.sp.toNat % 8 = 0
  /-- The return link is even. -/
  even : c.back &&& ~~~1 = c.back
  /-- The stack area can be written. -/
  write : Span p.writable (c.sp - 104) 329
  /-- The stack area can be read. -/
  read : Span p.readable (c.sp - 104) 329
  /-- All other inputs can be read. -/
  reads : Reads p.readable c size
  /-- The stack bound is aligned. -/
  guardAligned : (c.thread + 16).toNat % 8 = 0
  /-- The script fits its capacity, which is a valid Go slice capacity. -/
  room : size ≤ c.cap ∧ c.cap < 2 ^ 63
  /-- The script length is in the range of the tokenizer. -/
  small : size < 2 ^ 31
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size
  /-- The other inputs lie outside the stack area. -/
  away : Reads c.Off c size

end BtcLean.Impl.ISA.RV64.Separators
