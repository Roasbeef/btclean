import BtcLean.Impl.ISA.RV64.Chain.Go.HeaderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Ready
import BtcLean.Impl.ISA.RV64.Chain.Go.Returned
import BtcLean.Impl.ISA.RV64.WideTactic

/-!
  # The clock of a btcd node

  A header is not valid if its time lies too far in the future. The method
  `AdjustedTime` of the type `medianTime` reads the clock of the computer and
  adds the offset to the clocks of the peers.

  Nothing is known about the clock. A theorem about a check holds for each set
  of times that the clock can show, for example for a single time.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open Wide

/-- The `medianTime` at `p` shows one of these times at each call. They are
numbers of seconds since 1970. -/
structure Clock (G : Program) (p : Word) (times : Nat → Prop) : Prop where
  /-- `AdjustedTime` returns a time without nanoseconds. -/
  adjustedTime : ∀ (S : Given) (r : Nat → Word) (m : Memory),
    Ready G S r m [(r 2 + 8#64, 8)] [] G.deep G.fee → r 10 = p →
    Leads G.p G.lib ⟨0x2ec510#64, r, m⟩
      (Returned G ⟨0x2ec510#64, r, m⟩ [(r 2 + 8#64, 8)] G.fee fun q _ => ∃ now, times now ∧
        now < 2 ^ 40 ∧ q 10 = 0#64 ∧ q 11 = BitVec.ofNat 64 (now + epoch) ∧ q 12 = localZone)

end BtcLean.Impl.ISA.RV64.Go
