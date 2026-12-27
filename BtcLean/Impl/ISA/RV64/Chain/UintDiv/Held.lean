import BtcLean.Impl.ISA.RV64.WideCall
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # The numbers of the division loop in Core on RV64

  The loop subtracts shifted divisors from the rest.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.UintDiv

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- What the numbers in memory say about `n / d`. The divisor is shifted by
`s`, and the bits from `t` on are done. -/
structure Held (r : Nat → Word) (heap : Memory) (d n s t : Nat) : Prop where
  /-- The shifted divisor. -/
  divisor : number heap (r 2 - 200#64) 32 = d * 2 ^ s
  /-- The dividend is what is done and the rest. -/
  whole : n = number heap (r 10) 32 * d + number heap (r 2 - 168#64) 32
  /-- The rest is below the last shifted divisor. -/
  rest : number heap (r 2 - 168#64) 32 < d * 2 ^ t
  /-- The bits of the quotient below `t` are still zero. -/
  clean : number heap (r 10) 32 % 2 ^ t = 0

end BtcLean.Impl.ISA.RV64.Chain.UintDiv
