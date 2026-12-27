import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
# The arguments of Core's count for a redeem script on x86-64

`CScript::GetSigOpCount(const CScript& scriptSig) const` gets the script of the
spent output at RDI and the script of the input at RSI.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ScriptAt SeenAt)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- A call of the function. It uses 4328 bytes of stack. -/
structure RedeemSite (p : Permissions) (H : Heap (UserData p)) (r : Nat → Word)
    (lock sig : List UInt8) (m : Memory) : Prop where
  /-- The return address is canonical. -/
  link : Canonical (readLE m (r 4) 8)
  /-- The direction flag is clear. -/
  df : Forward r
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned (reads p) (writes p) 16 (r 4 - 4328#64, 4328)
  /-- The return address can be read. -/
  top : Shown (reads p) 8 (r 4, 8)
  /-- The stack and the return address are in use. -/
  taken : H.Owned m (r 4 - 4328#64) 4336
  /-- The script of the spent output. -/
  lockAt : SeenAt (user p) (r 4 - 4328#64, 4328) (r 7) lock m
  /-- The script of the input. -/
  sigAt : ScriptAt (user p) (r 6) sig m
  /-- It is not too long. -/
  small : sig.length ≤ largeLimit
  /-- There is room for the data of the pushes and for the last script. -/
  room : ∃ k, H.room m (k + 2 * sig.length)

end BtcLean.Impl.ISA.X86.Chain
