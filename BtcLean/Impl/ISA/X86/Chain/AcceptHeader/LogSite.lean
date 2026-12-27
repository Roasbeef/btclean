import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.LogCall

/-!
  # The conditions of a call for the log in `AcceptBlockHeader` of Core on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (LogCall)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the caller of the function `f` provides. The log is at `log` and the
`ChainstateManager` at `c`. -/
structure LogSite (p : Permissions) (H : Heap (UserData p)) (log c : Word) (f : LogCall)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned m (r 4 - 16384#64) 16384
  /-- The arguments. -/
  arguments : Arguments p H log c r m f
  /-- The place of a new string is in use and not on the stack. -/
  place : f.builds = true → Owned (reads p) (writes p) 8 (r 7, 32) ∧ H.Owned m (r 7) 32 ∧
    Apart (r 4 - 16384#64, 16384) (r 7, 32)
  /-- The function may request blocks. -/
  room : ∃ k, H.room m (k + 4)

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
