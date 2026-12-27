import BtcLean.Impl.ISA.RV64.Chain.AcceptHeader.LogCall

/-!
  # The conditions of a call for the log in `AcceptBlockHeader` of Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.AcceptHeader

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- What the caller of the function `f` provides. The log is at `log` and the
`ChainstateManager` at `c`. -/
structure LogSite (p : Permissions) (H : Heap (Data p)) (log c : Word) (f : LogCall)
    (r : Nat → Word) (m : Memory) : Prop where
  /-- The stack of the function is in use. -/
  stackTaken : H.Owned m (r 2 - 16384#64) 16384
  /-- The arguments. -/
  arguments : f.Arguments p H log c r m
  /-- The place of a new string is in use and not on the stack. -/
  place : f.builds = true → Owned p.readable p.writable 8 (r 10, 32) ∧ H.Owned m (r 10) 32 ∧
    Apart (r 2 - 16384#64, 16384) (r 10, 32)
  /-- The function may request blocks. -/
  room : ∃ k, H.room m (k + 4)

end BtcLean.Impl.ISA.RV64.Chain.AcceptHeader
