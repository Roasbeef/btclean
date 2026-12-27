import BtcLean.Impl.ISA.RV64.Chain.StringAt
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # The type `CopySite`

  This type belongs to `StringCopy.lean`:
  copying a string in Core on x86-64.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (StringAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of the constructor provides. RDI is the place for the new string and RSI the
source. -/
structure CopySite (p : Permissions) (H : Heap (UserData p)) (n : Nat) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4152#64, 4152)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 4 - 4152#64) 4160
  /-- The place for the string. -/
  object : Owned (reads p) (writes p) 8 (r 7, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 7) 32
  /-- The place is not on the stack. -/
  gap : Apart (r 4 - 4152#64, 4160) (r 7, 32)
  /-- The source. -/
  source : Owned (reads p) (writes p) 8 (r 6, 32)
  /-- It is in use. -/
  sourceTaken : H.Owned m (r 6) 32
  /-- The source is not on the stack. -/
  sourceGap : Apart (r 4 - 4152#64, 4160) (r 6, 32)
  /-- The two objects are apart. -/
  apart : Apart (r 7, 32) (r 6, 32)
  /-- The source is a string. -/
  string : ∃ bs, StringAt (user p) H (r 6) n bs m ∧
    ∀ q ∈ bs, Apart (r 4 - 4152#64, 4160) q ∧ Apart (r 7, 32) q
  /-- It is not too long. -/
  small : n + 1 ≤ 57344
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + 1)

end BtcLean.Impl.ISA.X86.Chain
