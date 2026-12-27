import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls

/-!
  # A call of a function that has not been proved yet

  Every contract for a function of the binary assumes the same about the call itself.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

/-- The stack of a function that is called. -/
abbrev calleeStack (r : Nat → Word) : Word × Nat := (r 2 - 4096#64, 4096)

/-- What holds for every call: an even return address and a stack that the program may use. -/
structure CallSite (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (calleeStack r)
  /-- It is in use. -/
  taken : H.Owned m (calleeStack r).1 (calleeStack r).2

end BtcLean.Impl.ISA.RV64.Chain
