import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.RV64.Chain.Since

/-!
  # The arguments of Core's count for a spent output

  `CScript::GetSigOpCount(const CScript& scriptSig)` gets the script of the
  spent output at A0 and the script of the input at A1. The spent output may
  lie in the coin cache, whose bytes the program can write.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- A call of the function. It uses 4368 bytes of stack. -/
structure RedeemSite (p : Permissions) (H : Heap (Data p)) (r : Nat → Word)
    (lock sig : List UInt8) (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4368#64, 4368)
  /-- The stack does not wrap around the address space. -/
  high : 4368 ≤ (r 2).toNat
  /-- The stack is in use. -/
  taken : H.Owned m (r 2 - 4368#64) 4368
  /-- The script of the spent output. -/
  lockAt : SeenAt p (r 2 - 4368#64, 4368) (r 10) lock m
  /-- The script of the input. -/
  sigAt : ScriptAt p (r 11) sig m
  /-- It is not too long. -/
  small : sig.length ≤ largeLimit
  /-- There is room for the data of the pushes and for the last script. -/
  room : ∃ k, H.room m (k + 2 * sig.length)

end BtcLean.Impl.ISA.RV64.Chain
